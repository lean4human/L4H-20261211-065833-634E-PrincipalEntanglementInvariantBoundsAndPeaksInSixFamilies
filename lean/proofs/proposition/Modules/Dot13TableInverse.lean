import Dot13Rows1
import Dot13Rows2
import Dot13Rows3

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData13 (i : Fin 17) :
    invRows13 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries i) := by
  fin_cases i
  · exact rowData13_0
  · exact rowData13_1
  · exact rowData13_2
  · exact rowData13_3
  · exact rowData13_4
  · exact rowData13_5
  · exact rowData13_6
  · exact rowData13_7
  · exact rowData13_8
  · exact rowData13_9
  · exact rowData13_10
  · exact rowData13_11
  · exact rowData13_12
  · exact rowData13_13
  · exact rowData13_14
  · exact rowData13_15
  · exact rowData13_16

private theorem all_colData13 (j : Fin 17) :
    minorCols13 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries13 k j) := by
  fin_cases j
  · exact colData13_0
  · exact colData13_1
  · exact colData13_2
  · exact colData13_3
  · exact colData13_4
  · exact colData13_5
  · exact colData13_6
  · exact colData13_7
  · exact colData13_8
  · exact colData13_9
  · exact colData13_10
  · exact colData13_11
  · exact colData13_12
  · exact colData13_13
  · exact colData13_14
  · exact colData13_15
  · exact colData13_16

private theorem all_dotRow13 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows13 i) (minorCols13 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow13_0
  · exact dotRow13_1
  · exact dotRow13_2
  · exact dotRow13_3
  · exact dotRow13_4
  · exact dotRow13_5
  · exact dotRow13_6
  · exact dotRow13_7
  · exact dotRow13_8
  · exact dotRow13_9
  · exact dotRow13_10
  · exact dotRow13_11
  · exact dotRow13_12
  · exact dotRow13_13
  · exact dotRow13_14
  · exact dotRow13_15
  · exact dotRow13_16

theorem inverse_entryTable13 :
    QuotientModel.checkInverse inverse13 (QuotientModel.residueTable entries13) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t13.inverseEntries)
    (QuotientModel.residueTable entries13) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows13 i) minorCols13
    (all_rowData13 i) all_colData13 (all_dotRow13 i)

end PrincipalNullity.FiniteChecks
