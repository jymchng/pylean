## Summary

<!-- What does this change and why? -->

## Type of change

- [ ] Bug fix
- [ ] New feature (tactic, automation, CLI, docs, ...)
- [ ] Refactor / cleanup
- [ ] Documentation only
- [ ] CI / tooling

## Trust boundary

- [ ] This change does **not** touch `src/pylean/kernel/`.
- [ ] This change touches the trusted kernel (explain below why it is sound).

<!-- If the kernel is touched: what invariant is preserved? Which tests cover it? -->

## Tests

<!-- How did you test it? Paste the commands and results. -->

```
pytest
```

## Checklist

- [ ] Tests added or updated for the change.
- [ ] Documentation updated (`docs/`, docstrings, README if user-visible).
- [ ] No new runtime dependencies.
- [ ] Fail-closed behaviour preserved (no check weakened).
- [ ] No secrets or personal data included.
