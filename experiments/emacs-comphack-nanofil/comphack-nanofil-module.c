/* comphack-nanofil-module.c: libnanofil as an Emacs module.

   (comphack-nanofil-module-compile COMMAND IR) hands the IR text to
   nanofil_compile_ir in this process and returns what it gives back:
   assembly text, or for NANOFIL_SHARED_ALLOCATED (3) the bytes of a
   shared object, as a unibyte string.  A refused module signals
   `error' with nanofil's reason.  */

#include <emacs-module.h>
#include <stdlib.h>
#include <string.h>
#include "nanofil.h"

int plugin_is_GPL_compatible;

static emacs_value
compile (emacs_env *env, ptrdiff_t nargs, emacs_value *args, void *data)
{
  (void) nargs; (void) data;
  intmax_t command = env->extract_integer (env, args[0]);
  ptrdiff_t len = 0;
  if (!env->copy_string_contents (env, args[1], NULL, &len))
    return NULL;
  char *ir = malloc (len);
  if (!ir || !env->copy_string_contents (env, args[1], ir, &len))
    {
      free (ir);
      return NULL;
    }
  char *out = NULL;
  size_t out_len = 0;
  int status = nanofil_compile_ir ((int) command, ir, len - 1, &out, &out_len);
  free (ir);
  if (status != 0)
    {
      const char *why = out ? out : "out of memory";
      emacs_value msg = env->make_string (env, why, strlen (why));
      free (out);
      env->non_local_exit_signal (env, env->intern (env, "error"),
                                  env->funcall (env, env->intern (env, "list"), 1, &msg));
      return NULL;
    }
  emacs_value result = env->make_unibyte_string (env, out, out_len);
  free (out);
  return result;
}

int
emacs_module_init (struct emacs_runtime *runtime)
{
  emacs_env *env = runtime->get_environment (runtime);
  emacs_value fn = env->make_function (env, 2, 2, compile,
                                       "Compile nanofil IR text with libnanofil.\n\n"
                                       "(fn COMMAND IR)", NULL);
  emacs_value args[] = { env->intern (env, "comphack-nanofil-module-compile"), fn };
  env->funcall (env, env->intern (env, "defalias"), 2, args);
  return 0;
}
