# Hasler’s first indices with equal Goldbach counts at successive even numbers

## Original statement

For each positive integer $k$, let $G(k)$ be the number of unordered pairs of odd primes $p\le q$ with $p+q=2k$. Equal primes are allowed.

The integers $1\le k\le 1972$ for which $G(k)=G(k+1)$ are precisely the following $55$ indices in increasing order.

$1, 3, 7, 8, 9, 11, 12$  
$17, 37, 58, 88, 103, 112, 118$  
$160, 196, 226, 247, 277, 283, 343$  
$382, 415, 455, 463, 502, 523, 532$  
$553, 592, 598, 613, 652, 667, 670$  
$682, 697, 751, 770, 817, 895, 901$  
$1012, 1018, 1048, 1123, 1153, 1198, 1318$  
$1393, 1420, 1708, 1831, 1942, 1972$

## Source or original work

M. F. Hasler supplied the list. The counting convention follows the entry by N. J. A. Sloane. H. J. Smith and T. D. Noe supplied comparison data.

## Definitions and assumptions

Count only odd primes, so $G(1)=G(2)=0$. A pair such as $3+3$ counts once.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

M. F. Hasler on equal Goldbach counts and Shyam Sunder Gupta’s question on three consecutive even numbers

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A364/A364166.seq

Paper 6b2f3788d1b735231f1fb711 / 3 / root

SHA-256: da57ec31e2df9456eb3435bb5949d83cc4ba715d490185a3a5801c7ad7850480

M. F. Hasler, OEIS A364166, revision six, lines two through five, the displayed indices and the defining comparison.

%S A364166 1,3,7,8,9,11,12,17,37,58,88,103,112,118,160,196,226,247,277,283,343,
%T A364166 382,415,455,463,502,523,532,553,592,598,613,652,667,670,682,697,751,
%U A364166 770,817,895,901,1012,1018,1048,1123,1153,1198,1318,1393,1420,1708,1831,1942,1972
%N A364166 Indices k such that A002375(k) = A002375(k+1) = number of decompositions of 2k into a sum of two odd primes.
