import Dot14Rows1
import Dot14Rows2
import Dot14Rows3

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData14 (i : Fin 17) :
    invRows14 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries i) := by
  fin_cases i
  · exact rowData14_0
  · exact rowData14_1
  · exact rowData14_2
  · exact rowData14_3
  · exact rowData14_4
  · exact rowData14_5
  · exact rowData14_6
  · exact rowData14_7
  · exact rowData14_8
  · exact rowData14_9
  · exact rowData14_10
  · exact rowData14_11
  · exact rowData14_12
  · exact rowData14_13
  · exact rowData14_14
  · exact rowData14_15
  · exact rowData14_16

private theorem all_colData14 (j : Fin 17) :
    minorCols14 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries14 k j) := by
  fin_cases j
  · exact colData14_0
  · exact colData14_1
  · exact colData14_2
  · exact colData14_3
  · exact colData14_4
  · exact colData14_5
  · exact colData14_6
  · exact colData14_7
  · exact colData14_8
  · exact colData14_9
  · exact colData14_10
  · exact colData14_11
  · exact colData14_12
  · exact colData14_13
  · exact colData14_14
  · exact colData14_15
  · exact colData14_16

private theorem all_dotRow14 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows14 i) (minorCols14 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow14_0
  · exact dotRow14_1
  · exact dotRow14_2
  · exact dotRow14_3
  · exact dotRow14_4
  · exact dotRow14_5
  · exact dotRow14_6
  · exact dotRow14_7
  · exact dotRow14_8
  · exact dotRow14_9
  · exact dotRow14_10
  · exact dotRow14_11
  · exact dotRow14_12
  · exact dotRow14_13
  · exact dotRow14_14
  · exact dotRow14_15
  · exact dotRow14_16

theorem inverse_entryTable14 :
    QuotientModel.checkInverse inverse14 (QuotientModel.residueTable entries14) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t14.inverseEntries)
    (QuotientModel.residueTable entries14) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows14 i) minorCols14
    (all_rowData14 i) all_colData14 (all_dotRow14 i)

end PrincipalNullity.FiniteChecks
