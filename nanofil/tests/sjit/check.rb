# Run with a local checkout of https://gitlab.com/fjc/ruby at
# edf8932d0ebedd9283bdbfab5d0a4cf0848683cb and a host CRuby (tested on 3.3.8):
#   FILCC=/tmp/filcc/bin/clang ruby check.rb /path/to/ruby /tmp/libnanofil
# Omit the package path to print the exact module sent to libnanofil.
require "rbconfig"
require "tmpdir"

abort "usage: ruby check.rb RUBY_SOURCE [LIBNANOFIL_PREFIX]" unless (1..2).cover?(ARGV.size)
direct = File.expand_path("lib/rubyvm/sjit/direct", ARGV[0])
require "#{direct}/cfg"
require "#{direct}/nanofil_emitter"

def increment(x) = x + 1
def odd(x) = x.odd?
def difference(x, y) = x - y

def byte_sum(str, n, acc)
  n.times { |i| acc += str.getbyte(i) }
  acc
end

methods = [:increment, :odd, :difference, :byte_sum]
cfgs = methods.map do |name|
  RubyVM::SJIT::Direct::MethodCFG.new(RubyVM::InstructionSequence.of(method(name)))
end
ir = RubyVM::SJIT::Direct::NanofilEmitter.try_generate_unit("0123456789abcdef" * 4, cfgs)
abort "SJIT declined #{methods.join(', ')}" unless ir
if ARGV.size == 1
  print ir
  exit
end

# Match the small-unit defaults in sjit/runtime.inc.
ENV["ANF_FIBER_MB"] ||= "4"
ENV["ANF_SLAB"] ||= "16777216"
ENV["ANF_ROOTS"] ||= "1048576"
ENV["ANF_RELEASE"] ||= "262144"
lib = File.realpath(ARGV[1])
Dir.mktmpdir do |dir|
  host = File.join(dir, "host")
  system(ENV.fetch("FILCC", "/tmp/filcc/bin/clang"), "-O2", "-Wall", "-Wextra", "-Werror", "-rdynamic",
         "-I#{ARGV[0]}/include", "-I#{RbConfig::CONFIG.fetch('rubyarchhdrdir')}", "-I#{lib}/include",
         File.join(__dir__, "host.c"), "-ldl", "-o", host, exception: true)
  IO.popen([host, "#{lib}/lib/libnanofil.so", ir], "r+b") do |io|
    bytes = "\xff\x00\x80".b + Random.new(1234).bytes(16_390)
    check = lambda do |base, last, seed|
      label = "[#{base}, #{last}) seed #{seed}"
      input = bytes.byteslice(0, last)
      expected = byte_sum(bytes.byteslice(base...last), last - base, seed)
      io.write([base, last, seed].pack("q<3"), input)
      got = Integer(io.gets || abort("#{label}: no result from kernel driver"))
      abort "#{label}: expected #{expected}, got #{got}" unless got == expected
      abort "#{label}: input changed" unless io.read(last) == input
      got
    end

    [0, 1, 7, 13].product((0..24).to_a, [0, -37, 12345, -(1 << 29), 1 << 29]) do |base, span, seed|
      check.call(base, base + span, seed)
    end

    # sjit/runtime.inc passes the same string base and carries the untagged
    # accumulator across 8192-byte chunks, including a final short chunk.
    acc = -123
    (0...bytes.size).step(8192) do |base|
      acc = check.call(base, [base + 8192, bytes.size].min, acc)
    end
    abort "chunked result differs from Ruby" unless acc == byte_sum(bytes, bytes.size, -123)
  end
  abort "SJIT host failed: #{$?}" unless $?.success?
end
puts "SJIT getbyte: all slices and 8192-byte chunks agree with Ruby"
