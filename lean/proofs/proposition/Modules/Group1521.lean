import Tables
open Hasler
lemma block1201 (k : ℕ) (a : 1201 ≤ k) (b : k < 1281) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 1201 80 (by decide) (by decide +kernel) k a b
lemma block1281 (k : ℕ) (a : 1281 ≤ k) (b : k < 1361) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 1281 80 (by decide) (by decide +kernel) k a b
lemma block1361 (k : ℕ) (a : 1361 ≤ k) (b : k < 1441) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 1361 80 (by decide) (by decide +kernel) k a b
lemma block1441 (k : ℕ) (a : 1441 ≤ k) (b : k < 1521) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 1441 80 (by decide) (by decide +kernel) k a b
lemma block1521 (k : ℕ) (a : 1521 ≤ k) (b : k < 1601) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 1521 80 (by decide) (by decide +kernel) k a b
