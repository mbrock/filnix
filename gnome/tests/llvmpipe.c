/* Draws one red triangle over a blue background with GLES2 on Mesa's
   llvmpipe, through EGL's surfaceless platform, and checks the pixels.
   llvmpipe compiles the shaders with the Fil-C runtime's LLVM JIT, so the
   colours are only right if JIT-compiled code ran. */
#include <EGL/egl.h>
#include <EGL/eglext.h>
#include <GLES2/gl2.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define W 64
#define H 64

static void die(const char *what)
{
    fprintf(stderr, "llvmpipe test: %s failed (egl 0x%x, gl 0x%x)\n", what,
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
    if (!ok)
        die("glCompileShader");
    return s;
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

    GLuint tex, fbo;
    glGenTextures(1, &tex);
    glBindTexture(GL_TEXTURE_2D, tex);
    glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA, W, H, 0, GL_RGBA, GL_UNSIGNED_BYTE, NULL);
    glGenFramebuffers(1, &fbo);
    glBindFramebuffer(GL_FRAMEBUFFER, fbo);
    glFramebufferTexture2D(GL_FRAMEBUFFER, GL_COLOR_ATTACHMENT0, GL_TEXTURE_2D, tex, 0);
    if (glCheckFramebufferStatus(GL_FRAMEBUFFER) != GL_FRAMEBUFFER_COMPLETE)
        die("glCheckFramebufferStatus");

    GLuint prog = glCreateProgram();
    glAttachShader(prog, shader(GL_VERTEX_SHADER,
                                "attribute vec2 p;\n"
                                "void main() { gl_Position = vec4(p, 0.0, 1.0); }\n"));
    glAttachShader(prog, shader(GL_FRAGMENT_SHADER,
                                "precision mediump float;\n"
                                "uniform vec4 c;\n"
                                "void main() { gl_FragColor = c; }\n"));
    glBindAttribLocation(prog, 0, "p");
    glLinkProgram(prog);
    GLint ok;
    glGetProgramiv(prog, GL_LINK_STATUS, &ok);
    if (!ok)
        die("glLinkProgram");
    glUseProgram(prog);
    glUniform4f(glGetUniformLocation(prog, "c"), 1.0f, 0.0f, 0.0f, 1.0f);

    /* The triangle covers the lower-left half: x + y < 0 in clip space. */
    static const GLfloat tri[] = {-1, -1, 1, -1, -1, 1};
    glViewport(0, 0, W, H);
    glClearColor(0.0f, 0.0f, 1.0f, 1.0f);
    glClear(GL_COLOR_BUFFER_BIT);
    glVertexAttribPointer(0, 2, GL_FLOAT, GL_FALSE, 0, tri);
    glEnableVertexAttribArray(0);
    glDrawArrays(GL_TRIANGLES, 0, 3);

    static unsigned char px[W * H * 4];
    glReadPixels(0, 0, W, H, GL_RGBA, GL_UNSIGNED_BYTE, px);
    if (glGetError() != GL_NO_ERROR)
        die("glReadPixels");

    /* Rows start at the bottom. (8, 8) is inside the triangle, (56, 56)
       outside it. */
    const unsigned char *in = px + (8 * W + 8) * 4, *out = px + (56 * W + 56) * 4;
    printf("inside %u,%u,%u outside %u,%u,%u\n", in[0], in[1], in[2], out[0], out[1], out[2]);
    if (!(in[0] == 255 && in[1] == 0 && in[2] == 0 && out[0] == 0 && out[1] == 0 && out[2] == 255)) {
        fprintf(stderr, "llvmpipe test: wrong pixels\n");
        return 1;
    }
    printf("llvmpipe ok\n");
    return 0;
}
