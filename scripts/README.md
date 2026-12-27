# The programs

What the site build, CI and the server run lies directly in this folder; what one needs only to extend the mathematics lies in the folders.
Every program says in its docstring what it does and how to call it. `CONTRIBUTING.md` says which to run after a change.

| Where | What | Needed |
|---|---|---|
| here | check and format the data (`validate_atlas.py`, `fmt_atlas.py`), build the bundle (`build_browser_data.py`, `export_*.py`), the Lean side (`sync_lean_stubs.py`, `lean_*.py`, `ext_certificate*.py`), counts in the documents (`status_numbers.py`), contributions, and `lit.py`, the literature campaign | daily |
| `atlas/` | the package behind them: data model, terms, checks, Lean output | daily |
| `tables/` | the programs that write the files in `data/ext/`; what each needs: `data/ext/README.md`. Also three on unstable groups at odd primes: `toda_odd_parts.py`, `odd_lambda.py`, and `integral_unstable.py`, which writes the integral groups of the stems 43 to 50 into the atlas | to extend or check a table |
| `stems/` | the arguments on the stable stems beyond the tables: differentials, hidden extensions, proof trees; they change no file of the site. The notes are in `research/`, first `stems-procedure.md` | for research |
| `literature/` | the package behind `lit.py`, and `pdf_library.py` and `reading_list.py` for the papers on one's own machine | for the campaign |
| `leads/` | new papers, day by day (`find_leads.py`, `leads_pr.py`) | on the server |

The tests find all of these folders (`pyproject.toml`); a program called by itself finds its neighbours, and adds the other folder where it needs one.
