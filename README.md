# First prime translate of the shortest admissible three dimensional Hilbert cube

## Original statement

For $H=\{0,2,12,14,18,20,30,32\}$, the least integer $m$ for which every element of $m+H$ is prime is $663569$.

## Source or original work

Jacek Szymkowiak gave this example in the entry and again in Minimal admissible Hilbert cubes.

## Definitions and assumptions

Test integer shifts. The set contains $0$, so the shift itself must be a positive prime.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Jacek Szymkowiak on minimum diameters of admissible and prime Hilbert cubes

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A398/A398220.seq

Paper 6b2f0965261a73f3bc59e0ce / 5 / root

SHA-256: b3a042955637456347f98cce490c606354a21fdc9a4193220b967667dbc2392b

Jacek Szymkowiak, OEIS A398220, revision twenty one, line ten, least prime translate in the three dimensional example.

%e A398220 a(3) = 32: the axes (2, 12, 18) give H = {0, 2, 12, 14, 18, 20, 30, 32}. H misses the residue 1 mod 2, 1 mod 3, 1 mod 5 and the residues 1, 3 mod 7, so it is admissible. The smallest m with m + H all prime is m = 663569: 663569, 663571, 663581, 663583, 663587, 663589, 663599, 663601.
