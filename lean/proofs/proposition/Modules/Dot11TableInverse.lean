import Dot11Rows1
import Dot11Rows2
import Dot11Rows3

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData11 (i : Fin 17) :
    invRows11 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries i) := by
  fin_cases i
  · exact rowData11_0
  · exact rowData11_1
  · exact rowData11_2
  · exact rowData11_3
  · exact rowData11_4
  · exact rowData11_5
  · exact rowData11_6
  · exact rowData11_7
  · exact rowData11_8
  · exact rowData11_9
  · exact rowData11_10
  · exact rowData11_11
  · exact rowData11_12
  · exact rowData11_13
  · exact rowData11_14
  · exact rowData11_15
  · exact rowData11_16

private theorem all_colData11 (j : Fin 17) :
    minorCols11 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries11 k j) := by
  fin_cases j
  · exact colData11_0
  · exact colData11_1
  · exact colData11_2
  · exact colData11_3
  · exact colData11_4
  · exact colData11_5
  · exact colData11_6
  · exact colData11_7
  · exact colData11_8
  · exact colData11_9
  · exact colData11_10
  · exact colData11_11
  · exact colData11_12
  · exact colData11_13
  · exact colData11_14
  · exact colData11_15
  · exact colData11_16

private theorem all_dotRow11 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows11 i) (minorCols11 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow11_0
  · exact dotRow11_1
  · exact dotRow11_2
  · exact dotRow11_3
  · exact dotRow11_4
  · exact dotRow11_5
  · exact dotRow11_6
  · exact dotRow11_7
  · exact dotRow11_8
  · exact dotRow11_9
  · exact dotRow11_10
  · exact dotRow11_11
  · exact dotRow11_12
  · exact dotRow11_13
  · exact dotRow11_14
  · exact dotRow11_15
  · exact dotRow11_16

theorem inverse_entryTable11 :
    QuotientModel.checkInverse inverse11 (QuotientModel.residueTable entries11) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t11.inverseEntries)
    (QuotientModel.residueTable entries11) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows11 i) minorCols11
    (all_rowData11 i) all_colData11 (all_dotRow11 i)

end PrincipalNullity.FiniteChecks
