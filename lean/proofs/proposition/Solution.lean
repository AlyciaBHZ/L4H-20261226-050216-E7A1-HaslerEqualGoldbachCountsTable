import Target
import Group321
import Group721
import Group1121
import Group1521
import Group1921
open Hasler
theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨by decide, by decide, ?_⟩
  intro k l r
  by_cases h1 : k < 81
  · exact block1 k (by omega) h1
  by_cases h81 : k < 161
  · exact block81 k (by omega) h81
  by_cases h161 : k < 241
  · exact block161 k (by omega) h161
  by_cases h241 : k < 321
  · exact block241 k (by omega) h241
  by_cases h321 : k < 401
  · exact block321 k (by omega) h321
  by_cases h401 : k < 481
  · exact block401 k (by omega) h401
  by_cases h481 : k < 561
  · exact block481 k (by omega) h481
  by_cases h561 : k < 641
  · exact block561 k (by omega) h561
  by_cases h641 : k < 721
  · exact block641 k (by omega) h641
  by_cases h721 : k < 801
  · exact block721 k (by omega) h721
  by_cases h801 : k < 881
  · exact block801 k (by omega) h801
  by_cases h881 : k < 961
  · exact block881 k (by omega) h881
  by_cases h961 : k < 1041
  · exact block961 k (by omega) h961
  by_cases h1041 : k < 1121
  · exact block1041 k (by omega) h1041
  by_cases h1121 : k < 1201
  · exact block1121 k (by omega) h1121
  by_cases h1201 : k < 1281
  · exact block1201 k (by omega) h1201
  by_cases h1281 : k < 1361
  · exact block1281 k (by omega) h1281
  by_cases h1361 : k < 1441
  · exact block1361 k (by omega) h1361
  by_cases h1441 : k < 1521
  · exact block1441 k (by omega) h1441
  by_cases h1521 : k < 1601
  · exact block1521 k (by omega) h1521
  by_cases h1601 : k < 1681
  · exact block1601 k (by omega) h1601
  by_cases h1681 : k < 1761
  · exact block1681 k (by omega) h1681
  by_cases h1761 : k < 1841
  · exact block1761 k (by omega) h1761
  by_cases h1841 : k < 1921
  · exact block1841 k (by omega) h1841
  by_cases h1921 : k < 1973
  · exact block1921 k (by omega) h1921
  omega
