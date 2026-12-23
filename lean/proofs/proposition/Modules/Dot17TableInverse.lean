import Dot17Rows1
import Dot17Rows2
import Dot17Rows3

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData17 (i : Fin 17) :
    invRows17 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries i) := by
  fin_cases i
  · exact rowData17_0
  · exact rowData17_1
  · exact rowData17_2
  · exact rowData17_3
  · exact rowData17_4
  · exact rowData17_5
  · exact rowData17_6
  · exact rowData17_7
  · exact rowData17_8
  · exact rowData17_9
  · exact rowData17_10
  · exact rowData17_11
  · exact rowData17_12
  · exact rowData17_13
  · exact rowData17_14
  · exact rowData17_15
  · exact rowData17_16

private theorem all_colData17 (j : Fin 17) :
    minorCols17 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries17 k j) := by
  fin_cases j
  · exact colData17_0
  · exact colData17_1
  · exact colData17_2
  · exact colData17_3
  · exact colData17_4
  · exact colData17_5
  · exact colData17_6
  · exact colData17_7
  · exact colData17_8
  · exact colData17_9
  · exact colData17_10
  · exact colData17_11
  · exact colData17_12
  · exact colData17_13
  · exact colData17_14
  · exact colData17_15
  · exact colData17_16

private theorem all_dotRow17 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows17 i) (minorCols17 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow17_0
  · exact dotRow17_1
  · exact dotRow17_2
  · exact dotRow17_3
  · exact dotRow17_4
  · exact dotRow17_5
  · exact dotRow17_6
  · exact dotRow17_7
  · exact dotRow17_8
  · exact dotRow17_9
  · exact dotRow17_10
  · exact dotRow17_11
  · exact dotRow17_12
  · exact dotRow17_13
  · exact dotRow17_14
  · exact dotRow17_15
  · exact dotRow17_16

theorem inverse_entryTable17 :
    QuotientModel.checkInverse inverse17 (QuotientModel.residueTable entries17) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t17.inverseEntries)
    (QuotientModel.residueTable entries17) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows17 i) minorCols17
    (all_rowData17 i) all_colData17 (all_dotRow17 i)

end PrincipalNullity.FiniteChecks
