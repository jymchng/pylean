# Support

## Start with the docs

| Question | Document |
| --- | --- |
| How is PyLean structured? | [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) |
| How do the kernel and tactics work? | [docs/DESIGN.md](docs/DESIGN.md) |
| What does a command do? | [docs/CLI.md](docs/CLI.md) |
| What does a word mean? | [docs/GLOSSARY.md](docs/GLOSSARY.md) |
| Common questions | [docs/FAQ.md](docs/FAQ.md) |
| What is finished and what is not? | [docs/ROADMAP.md](docs/ROADMAP.md) |
| How do I contribute? | [CONTRIBUTING.md](CONTRIBUTING.md) |

## Ask a question or report a problem

- **Bug**: open an issue with the bug report template and include the
  command, the version (`pylean version`), your Python version and a
  minimal reproduction.
- **Feature idea**: use the feature request template; explain the use case
  and, if it touches the kernel, the soundness argument.
- **Security issue**: follow [SECURITY.md](SECURITY.md) -- do not post
  exploit details publicly.
- **Conduct issue**: follow [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md).

Issues live at <https://github.com/jymchng/pylean/issues>.

## Before opening an issue

1. Check [docs/FAQ.md](docs/FAQ.md) and search existing issues.
2. Reproduce on a clean checkout with the current `main`.
3. Reduce the example as far as you can (a failing theorem statement,
   a small Python file, a CLI invocation).

## What to include

```
pylean version
python --version
uname -a          # or your OS
```

plus the full traceback or kernel error output and the smallest input
that triggers it.

## No commercial support

PyLean is an open-source project without commercial support or SLAs.
Help comes from the community and maintainers on a best-effort basis.
