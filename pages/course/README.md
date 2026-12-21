# The course

The course tells how people came to trust proofs, from Aristotle to
programs that write proofs nobody reads. Each chapter is one page that is
a story and a piece of formal mathematics at once. `the-letter/` is the
pattern to follow, and this file says what it does.

## What a chapter has

1. **A worry.** One person, at one moment, is bothered by one question.
   The chapter opens there and stays with them.
2. **Two or three pictures**, drawn by code (below).
3. **Something to try** that lets the reader fail in the way that matters
   before the text explains why. It is small, works from the keyboard and
   on a phone, and tells the reader what just happened in words.
4. **A theorem** that is exactly what the reader ran into, proved in
   `nanofil/course/NAME.v` without axioms and shown on the page as the
   site draws it. The prose says it in plain words beside it.
5. **What it led to**, a link to the next chapter, and sources.

A chapter takes about ten minutes to read. It has one idea.

## The writing

- Follow "Writing for the site" in `AGENTS.md`: complete, plain sentences
  that can be read aloud. No slogans, no rhetorical fragments, no
  suspense tricks. The events are dramatic enough.
- Every date and event has a source, checked by reading it, and the page
  lists its sources. What people thought or felt is said only when they
  said so. A scene we made up is called imagined in its caption.
- Quote at most a few words of anything, and never invent a quotation.
- Do not hide what a theorem leaves out. If the Rocq statement is an
  abstraction of the historical one, the page says how.

## The pictures

`pastel.js` is a box of pastels. A scene is a module that returns a
`Drawing` with its strokes in the order a hand would lay them: the far
things first, then the people, and the blue last. `paint.js` draws it in
front of the reader, and `node pages/course/draw.mjs SCENE.js OUT.png`
draws it to a file so you can look at it. Look, and then draw it again.

- **Blue is a rule.** Pure blue, `#1534c4`, marks the place in the picture
  where somebody judges, as Frege's stroke does. It appears once or twice,
  it is nearly always upright, and nothing else is blue. Dark skies and
  shadows are violet, brown or green-black.
- Light is yellow, `#ffd21f`, and comes from one source in the picture:
  a window, a lamp, a fire, a screen.
- Big shapes, few things, and a lot of plain wall or sky. A figure is a
  dark mass with a lit edge, seen from the side or from behind. Faces are
  small and simple. Let paper show through.
- No writing in the pictures, since the page can write. A page of a book
  has lines, not letters.
- Do not imitate an existing comic or artist. Do not draw living people.

## Making one

`scripts/course-preview SLUG [PORT]` draws the chapter's Rocq, fills the
page and serves it. Compile the Rocq with `rocq c`, and check it with
`Print Assumptions` (every theorem "Closed under the global context").
