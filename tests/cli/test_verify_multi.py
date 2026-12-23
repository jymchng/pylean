"""Several files and a directory for ``verify-program`` / ``report``.

Both commands used to take exactly one file, so verifying a package meant a
shell loop that loses the exit code.  They now share ``check``'s path
expansion (``_expand_paths``): several files, or a directory expanded
recursively and sorted.  Every file is processed even after one fails, the
exit code is non-zero when any file has an unresolved obligation, and the
per-file output is prefixed with the path when more than one is given.
"""

import json

from pylean.cli.main import build_parser, main

GOOD_CONTRACT = """\
from pylean.verification import contract, requires, ensures


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 1)
def increment(x):
    return x + 1
"""

BAD_CONTRACT = """\
from pylean.verification import contract, requires, ensures


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 2)
def increment(x):
    return x + 1
"""


def _write(directory, name, text):
    path = directory / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return str(path)


def _json_documents(text):
    """Every JSON document in ``text`` (check-style concatenation)."""
    decoder = json.JSONDecoder()
    docs, i = [], 0
    while i < len(text):
        while i < len(text) and text[i].isspace():
            i += 1
        if i >= len(text):
            break
        doc, i = decoder.raw_decode(text, i)
        docs.append(doc)
    return docs


def test_parser_accepts_several_files():
    parser = build_parser()
    assert parser.parse_args(["verify-program", "a.py", "b.py"]).files == [
        "a.py", "b.py"]
    assert parser.parse_args(["report", "a.py", "b.py"]).files == [
        "a.py", "b.py"]


def test_one_file_keeps_unprefixed_output(tmp_path, capsys):
    path = _write(tmp_path, "one.py", GOOD_CONTRACT)
    assert main(["verify-program", path]) == 0
    out = capsys.readouterr().out
    assert not out.startswith("== ")
    assert "\n== " not in out
    assert "Result:  VERIFIED" in out


def test_two_files_are_both_verified_and_prefixed(tmp_path, capsys):
    a = _write(tmp_path, "a.py", GOOD_CONTRACT)
    b = _write(tmp_path, "b.py", GOOD_CONTRACT)
    assert main(["verify-program", a, b]) == 0
    out = capsys.readouterr().out
    assert out.count("Verification Report") == 2
    assert ("== " + a) in out
    assert ("== " + b) in out


def test_a_directory_is_expanded_recursively_and_sorted(tmp_path, capsys):
    first = _write(tmp_path / "pkg", "a.py", GOOD_CONTRACT)
    second = _write(tmp_path / "pkg" / "sub", "b.py", GOOD_CONTRACT)
    assert main(["verify-program", str(tmp_path / "pkg")]) == 0
    out = capsys.readouterr().out
    assert ("== " + first) in out
    assert ("== " + second) in out
    assert out.index("== " + first) < out.index("== " + second)


def test_mixed_results_process_every_file_and_exit_nonzero(tmp_path, capsys):
    bad = _write(tmp_path, "a_bad.py", BAD_CONTRACT)
    good = _write(tmp_path, "b_good.py", GOOD_CONTRACT)
    for command in ("verify-program", "report"):
        assert main([command, bad, good]) == 1
        out = capsys.readouterr().out
        # the failing file did not stop the good one from being verified
        assert ("== " + bad) in out
        assert ("== " + good) in out
        assert out.index("== " + bad) < out.index("== " + good)
        assert "Result:  FAILED" in out
        assert "Result:  VERIFIED" in out


def test_json_emits_one_document_per_file(tmp_path, capsys):
    a = _write(tmp_path, "a.py", GOOD_CONTRACT)
    b = _write(tmp_path, "b.py", BAD_CONTRACT)
    assert main(["report", "--json", a, b]) == 1
    docs = _json_documents(capsys.readouterr().out)
    assert len(docs) == 2
    assert docs[0][0]["verified"] is True
    assert docs[1][0]["verified"] is False


def test_missing_path_is_a_clear_error(tmp_path, capsys):
    missing = str(tmp_path / "no_such_file.py")
    assert main(["verify-program", missing]) == 1
    err = capsys.readouterr().err
    assert "ERROR loading" in err
    assert missing in err
    assert "Traceback" not in err


def test_directory_without_python_files_is_an_error(tmp_path, capsys):
    empty = tmp_path / "empty"
    empty.mkdir()
    assert main(["verify-program", str(empty)]) == 1
    err = capsys.readouterr().err
    assert "ERROR: no .py files under" in err
    assert "Traceback" not in err
