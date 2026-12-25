# Oracle compiler

Compiles a feature, groups the complaints that share a cause, and writes the repair that fits. No model runs in here.

Horus is the rail: it hands out the job and runs the checks. Archimedes is the calculus: it says whether one answer fits, several or none. This repository is the engine: it lists the possible answers and writes the text of the one that fits.

`engine.py JOB.json` is the only way in. Its head says what a job holds and what comes back. Each module in `emit/` writes one kind of text.

Tests: `ARCHIMEDES=.../archimedes.py LEGIS=.../legis/scripts python3 -m unittest discover -s tests`

## emit/repair.py

A job gets one answer: every repair that has no rival, written in one call; or the repairs that fit one spot, for the model to pick from; or a function no listed repair ends, for the model to write. Horus fires the job again until it prints `clean`, or `none` with nothing in `open`. The model names one of the repairs that fit, which comes back as `pick`, or writes its own in the files, which the next call compiles.

`lang/` asks the public compilers, pyright and tsc, and lists the repairs. A report counts as a fault only when it proves one: the code can't be read, a name does not exist, a call has the wrong parts, or a value is not what the contract says. The rest is counted on stderr and left alone.

The tests need `pyright`, and for TypeScript `TYPESCRIPT`, the installed `typescript` package.

`ARCHIMEDES` comes from [Archimedes](https://github.com/andyfunke/archimedes) and `LEGIS` from [Legis](https://github.com/andyfunke/legis) (`skills/legis/scripts`). The engine needs newer versions of both than those published so far: an `archimedes.py` with `fit` (after `f93c200`), and a `contracts_gen.py` that lets every operation be refused (after `606fa97`). With the published ones the tests fail.
