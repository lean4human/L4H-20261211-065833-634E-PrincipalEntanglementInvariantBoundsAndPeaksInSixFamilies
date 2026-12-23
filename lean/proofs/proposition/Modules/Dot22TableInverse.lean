import Dot22Rows1
import Dot22Rows2
import Dot22Rows3

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData22 (i : Fin 17) :
    invRows22 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries i) := by
  fin_cases i
  · exact rowData22_0
  · exact rowData22_1
  · exact rowData22_2
  · exact rowData22_3
  · exact rowData22_4
  · exact rowData22_5
  · exact rowData22_6
  · exact rowData22_7
  · exact rowData22_8
  · exact rowData22_9
  · exact rowData22_10
  · exact rowData22_11
  · exact rowData22_12
  · exact rowData22_13
  · exact rowData22_14
  · exact rowData22_15
  · exact rowData22_16

private theorem all_colData22 (j : Fin 17) :
    minorCols22 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries22 k j) := by
  fin_cases j
  · exact colData22_0
  · exact colData22_1
  · exact colData22_2
  · exact colData22_3
  · exact colData22_4
  · exact colData22_5
  · exact colData22_6
  · exact colData22_7
  · exact colData22_8
  · exact colData22_9
  · exact colData22_10
  · exact colData22_11
  · exact colData22_12
  · exact colData22_13
  · exact colData22_14
  · exact colData22_15
  · exact colData22_16

private theorem all_dotRow22 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows22 i) (minorCols22 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow22_0
  · exact dotRow22_1
  · exact dotRow22_2
  · exact dotRow22_3
  · exact dotRow22_4
  · exact dotRow22_5
  · exact dotRow22_6
  · exact dotRow22_7
  · exact dotRow22_8
  · exact dotRow22_9
  · exact dotRow22_10
  · exact dotRow22_11
  · exact dotRow22_12
  · exact dotRow22_13
  · exact dotRow22_14
  · exact dotRow22_15
  · exact dotRow22_16

theorem inverse_entryTable22 :
    QuotientModel.checkInverse inverse22 (QuotientModel.residueTable entries22) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t22.inverseEntries)
    (QuotientModel.residueTable entries22) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows22 i) minorCols22
    (all_rowData22 i) all_colData22 (all_dotRow22 i)

end PrincipalNullity.FiniteChecks
