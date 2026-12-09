/* Exercises more of llvmpipe's shader compiler than the triangle test does,
   with GLES2 through EGL's surfaceless platform, and checks the pixels.

   The first pass covers the framebuffer with a fragment shader that samples
   a 4x4 texture in a loop. The loop runs to 16 but breaks after n
   iterations, with n a uniform, and each iteration moves one texel to the
   right, so with n = 4 and GL_REPEAT a pixel gets the mean of its texture
   row. Texel (i, j) is (64 i, 64 j, 255), so the mean is (96, 64 j, 255).

   The second pass blends green at alpha 0.5 over the right half, except
   where gl_FragCoord.y > 48, which it discards. */
#include <EGL/egl.h>
#include <EGL/eglext.h>
#include <GLES2/gl2.h>
#include <stdio.h>
#include <stdlib.h>

#define W 64
#define H 64

static void die(const char *what)
{
    fprintf(stderr, "llvmpipe shaders test: %s failed (egl 0x%x, gl 0x%x)\n", what,
            eglGetError(), glGetError());
    exit(1);
}

static GLuint shader(GLenum type, const char *src)
{
    GLuint s = glCreateShader(type);
    glShaderSource(s, 1, &src, NULL);
    glCompileShader(s);
    GLint ok;
    glGetShaderiv(s, GL_COMPILE_STATUS, &ok);
    if (!ok) {
        char log[1024];
        glGetShaderInfoLog(s, sizeof log, NULL, log);
        fprintf(stderr, "%s\n", log);
        die("glCompileShader");
    }
    return s;
}

static GLuint program(const char *vs, const char *fs)
{
    GLuint prog = glCreateProgram();
    glAttachShader(prog, shader(GL_VERTEX_SHADER, vs));
    glAttachShader(prog, shader(GL_FRAGMENT_SHADER, fs));
    glBindAttribLocation(prog, 0, "p");
    glLinkProgram(prog);
    GLint ok;
    glGetProgramiv(prog, GL_LINK_STATUS, &ok);
    if (!ok)
        die("glLinkProgram");
    return prog;
}

static unsigned char px[W * H * 4];

static int check(int x, int y, int r, int g, int b)
{
    const unsigned char *p = px + (y * W + x) * 4;
    int ok = abs(p[0] - r) <= 2 && abs(p[1] - g) <= 2 && abs(p[2] - b) <= 2;
    printf("(%d, %d) is %u,%u,%u, expected %d,%d,%d%s\n", x, y, p[0], p[1], p[2], r, g, b,
           ok ? "" : ": wrong");
    return ok;
}

int main(void)
{
    PFNEGLGETPLATFORMDISPLAYEXTPROC getPlatformDisplay =
        (PFNEGLGETPLATFORMDISPLAYEXTPROC)eglGetProcAddress("eglGetPlatformDisplayEXT");
    if (!getPlatformDisplay)
        die("eglGetProcAddress");
    EGLDisplay dpy = getPlatformDisplay(EGL_PLATFORM_SURFACELESS_MESA, EGL_DEFAULT_DISPLAY, NULL);
    if (!eglInitialize(dpy, NULL, NULL))
        die("eglInitialize");
    if (!eglBindAPI(EGL_OPENGL_ES_API))
        die("eglBindAPI");

    static const EGLint config_attrs[] = {EGL_SURFACE_TYPE, EGL_PBUFFER_BIT,
                                          EGL_RENDERABLE_TYPE, EGL_OPENGL_ES2_BIT, EGL_NONE};
    EGLConfig config;
    EGLint n;
    if (!eglChooseConfig(dpy, config_attrs, &config, 1, &n) || n < 1)
        die("eglChooseConfig");
    static const EGLint ctx_attrs[] = {EGL_CONTEXT_CLIENT_VERSION, 2, EGL_NONE};
    EGLContext ctx = eglCreateContext(dpy, config, EGL_NO_CONTEXT, ctx_attrs);
    if (ctx == EGL_NO_CONTEXT)
        die("eglCreateContext");
    if (!eglMakeCurrent(dpy, EGL_NO_SURFACE, EGL_NO_SURFACE, ctx))
        die("eglMakeCurrent");
    printf("renderer: %s\n", (const char *)glGetString(GL_RENDERER));

    GLuint target, fbo;
    glGenTextures(1, &target);
    glBindTexture(GL_TEXTURE_2D, target);
    glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA, W, H, 0, GL_RGBA, GL_UNSIGNED_BYTE, NULL);
    glGenFramebuffers(1, &fbo);
    glBindFramebuffer(GL_FRAMEBUFFER, fbo);
    glFramebufferTexture2D(GL_FRAMEBUFFER, GL_COLOR_ATTACHMENT0, GL_TEXTURE_2D, target, 0);
    if (glCheckFramebufferStatus(GL_FRAMEBUFFER) != GL_FRAMEBUFFER_COMPLETE)
        die("glCheckFramebufferStatus");

    unsigned char texels[4 * 4 * 4];
    for (int j = 0; j < 4; j++)
        for (int i = 0; i < 4; i++) {
            unsigned char *t = texels + (j * 4 + i) * 4;
            t[0] = 64 * i;
            t[1] = 64 * j;
            t[2] = 255;
            t[3] = 255;
        }
    GLuint tex;
    glActiveTexture(GL_TEXTURE0);
    glGenTextures(1, &tex);
    glBindTexture(GL_TEXTURE_2D, tex);
    glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA, 4, 4, 0, GL_RGBA, GL_UNSIGNED_BYTE, texels);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_NEAREST);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_NEAREST);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_S, GL_REPEAT);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_T, GL_REPEAT);

    static const char *vs = "attribute vec2 p;\n"
                            "varying vec2 uv;\n"
                            "void main() {\n"
                            "  uv = p * 0.5 + 0.5;\n"
                            "  gl_Position = vec4(p, 0.0, 1.0);\n"
                            "}\n";
    GLuint row_mean = program(vs, "precision mediump float;\n"
                                  "uniform sampler2D t;\n"
                                  "uniform int n;\n"
                                  "varying vec2 uv;\n"
                                  "void main() {\n"
                                  "  vec4 sum = vec4(0.0);\n"
                                  "  for (int i = 0; i < 16; i++) {\n"
                                  "    if (i >= n) break;\n"
                                  "    sum += texture2D(t, uv + vec2(float(i) * 0.25, 0.0));\n"
                                  "  }\n"
                                  "  gl_FragColor = sum / float(n);\n"
                                  "}\n");
    GLuint green = program(vs, "precision mediump float;\n"
                               "varying vec2 uv;\n"
                               "void main() {\n"
                               "  if (gl_FragCoord.y > 48.0) discard;\n"
                               "  gl_FragColor = vec4(0.0, 1.0, 0.0, 0.5);\n"
                               "}\n");

    glViewport(0, 0, W, H);
    glClearColor(0.0f, 0.0f, 0.0f, 1.0f);
    glClear(GL_COLOR_BUFFER_BIT);
    glEnableVertexAttribArray(0);

    static const GLfloat screen[] = {-1, -1, 1, -1, -1, 1, 1, 1};
    glUseProgram(row_mean);
    glUniform1i(glGetUniformLocation(row_mean, "t"), 0);
    glUniform1i(glGetUniformLocation(row_mean, "n"), 4);
    glVertexAttribPointer(0, 2, GL_FLOAT, GL_FALSE, 0, screen);
    glDrawArrays(GL_TRIANGLE_STRIP, 0, 4);

    static const GLfloat right[] = {0, -1, 1, -1, 0, 1, 1, 1};
    glUseProgram(green);
    glEnable(GL_BLEND);
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    glVertexAttribPointer(0, 2, GL_FLOAT, GL_FALSE, 0, right);
    glDrawArrays(GL_TRIANGLE_STRIP, 0, 4);

    glReadPixels(0, 0, W, H, GL_RGBA, GL_UNSIGNED_BYTE, px);
    if (glGetError() != GL_NO_ERROR)
        die("glReadPixels");

    /* Rows start at the bottom; pixel row y samples texture row y / 16. */
    int ok = 1;
    ok &= check(8, 8, 96, 0, 255);
    ok &= check(8, 40, 96, 128, 255);
    ok &= check(8, 56, 96, 192, 255);
    /* Half green over (96, 64, 255). */
    ok &= check(40, 24, 48, 160, 128);
    /* Discarded, so still the row mean. */
    ok &= check(40, 56, 96, 192, 255);
    if (!ok) {
        fprintf(stderr, "llvmpipe shaders test: wrong pixels\n");
        return 1;
    }
    printf("llvmpipe shaders ok\n");
    return 0;
}
