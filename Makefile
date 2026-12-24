.PHONY: paper check check-abc
paper:
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex
	cd paper && bibtex main
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex
	cp paper/main.pdf PrimeDivisors.pdf

check:
	python3 verification/check.py lean

check-abc:
	python3 verification/check.py abc
