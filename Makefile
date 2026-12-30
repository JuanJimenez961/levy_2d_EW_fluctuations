.PHONY: all paper proof audit replay check
all: paper audit

check:
	python3 verification/check.py

paper:
	cd manuscript && latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex companion.tex

proof:
	cd lean && lake build NonlinearEW

audit: proof
	cd lean && lake env lean Audit.lean && lake env lean AllAxioms.lean

replay: proof
	cd lean && LEAN_NUM_THREADS=1 lake env leanchecker --verbose --fresh NonlinearEW
