import Dot16Rows1
import Dot16Rows2
import Dot16Rows3

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData16 (i : Fin 17) :
    invRows16 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries i) := by
  fin_cases i
  · exact rowData16_0
  · exact rowData16_1
  · exact rowData16_2
  · exact rowData16_3
  · exact rowData16_4
  · exact rowData16_5
  · exact rowData16_6
  · exact rowData16_7
  · exact rowData16_8
  · exact rowData16_9
  · exact rowData16_10
  · exact rowData16_11
  · exact rowData16_12
  · exact rowData16_13
  · exact rowData16_14
  · exact rowData16_15
  · exact rowData16_16

private theorem all_colData16 (j : Fin 17) :
    minorCols16 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries16 k j) := by
  fin_cases j
  · exact colData16_0
  · exact colData16_1
  · exact colData16_2
  · exact colData16_3
  · exact colData16_4
  · exact colData16_5
  · exact colData16_6
  · exact colData16_7
  · exact colData16_8
  · exact colData16_9
  · exact colData16_10
  · exact colData16_11
  · exact colData16_12
  · exact colData16_13
  · exact colData16_14
  · exact colData16_15
  · exact colData16_16

private theorem all_dotRow16 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows16 i) (minorCols16 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow16_0
  · exact dotRow16_1
  · exact dotRow16_2
  · exact dotRow16_3
  · exact dotRow16_4
  · exact dotRow16_5
  · exact dotRow16_6
  · exact dotRow16_7
  · exact dotRow16_8
  · exact dotRow16_9
  · exact dotRow16_10
  · exact dotRow16_11
  · exact dotRow16_12
  · exact dotRow16_13
  · exact dotRow16_14
  · exact dotRow16_15
  · exact dotRow16_16

theorem inverse_entryTable16 :
    QuotientModel.checkInverse inverse16 (QuotientModel.residueTable entries16) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t16.inverseEntries)
    (QuotientModel.residueTable entries16) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows16 i) minorCols16
    (all_rowData16 i) all_colData16 (all_dotRow16 i)

end PrincipalNullity.FiniteChecks
