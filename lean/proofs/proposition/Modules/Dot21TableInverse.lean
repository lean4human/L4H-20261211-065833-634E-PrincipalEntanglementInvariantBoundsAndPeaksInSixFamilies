import Dot21Rows1
import Dot21Rows2
import Dot21Rows3

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData21 (i : Fin 17) :
    invRows21 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries i) := by
  fin_cases i
  · exact rowData21_0
  · exact rowData21_1
  · exact rowData21_2
  · exact rowData21_3
  · exact rowData21_4
  · exact rowData21_5
  · exact rowData21_6
  · exact rowData21_7
  · exact rowData21_8
  · exact rowData21_9
  · exact rowData21_10
  · exact rowData21_11
  · exact rowData21_12
  · exact rowData21_13
  · exact rowData21_14
  · exact rowData21_15
  · exact rowData21_16

private theorem all_colData21 (j : Fin 17) :
    minorCols21 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries21 k j) := by
  fin_cases j
  · exact colData21_0
  · exact colData21_1
  · exact colData21_2
  · exact colData21_3
  · exact colData21_4
  · exact colData21_5
  · exact colData21_6
  · exact colData21_7
  · exact colData21_8
  · exact colData21_9
  · exact colData21_10
  · exact colData21_11
  · exact colData21_12
  · exact colData21_13
  · exact colData21_14
  · exact colData21_15
  · exact colData21_16

private theorem all_dotRow21 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows21 i) (minorCols21 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow21_0
  · exact dotRow21_1
  · exact dotRow21_2
  · exact dotRow21_3
  · exact dotRow21_4
  · exact dotRow21_5
  · exact dotRow21_6
  · exact dotRow21_7
  · exact dotRow21_8
  · exact dotRow21_9
  · exact dotRow21_10
  · exact dotRow21_11
  · exact dotRow21_12
  · exact dotRow21_13
  · exact dotRow21_14
  · exact dotRow21_15
  · exact dotRow21_16

theorem inverse_entryTable21 :
    QuotientModel.checkInverse inverse21 (QuotientModel.residueTable entries21) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t21.inverseEntries)
    (QuotientModel.residueTable entries21) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows21 i) minorCols21
    (all_rowData21 i) all_colData21 (all_dotRow21 i)

end PrincipalNullity.FiniteChecks
