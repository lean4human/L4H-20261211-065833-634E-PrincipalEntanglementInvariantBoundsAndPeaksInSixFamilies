import Dot12Rows1
import Dot12Rows2
import Dot12Rows3

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData12 (i : Fin 17) :
    invRows12 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries i) := by
  fin_cases i
  · exact rowData12_0
  · exact rowData12_1
  · exact rowData12_2
  · exact rowData12_3
  · exact rowData12_4
  · exact rowData12_5
  · exact rowData12_6
  · exact rowData12_7
  · exact rowData12_8
  · exact rowData12_9
  · exact rowData12_10
  · exact rowData12_11
  · exact rowData12_12
  · exact rowData12_13
  · exact rowData12_14
  · exact rowData12_15
  · exact rowData12_16

private theorem all_colData12 (j : Fin 17) :
    minorCols12 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries12 k j) := by
  fin_cases j
  · exact colData12_0
  · exact colData12_1
  · exact colData12_2
  · exact colData12_3
  · exact colData12_4
  · exact colData12_5
  · exact colData12_6
  · exact colData12_7
  · exact colData12_8
  · exact colData12_9
  · exact colData12_10
  · exact colData12_11
  · exact colData12_12
  · exact colData12_13
  · exact colData12_14
  · exact colData12_15
  · exact colData12_16

private theorem all_dotRow12 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows12 i) (minorCols12 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow12_0
  · exact dotRow12_1
  · exact dotRow12_2
  · exact dotRow12_3
  · exact dotRow12_4
  · exact dotRow12_5
  · exact dotRow12_6
  · exact dotRow12_7
  · exact dotRow12_8
  · exact dotRow12_9
  · exact dotRow12_10
  · exact dotRow12_11
  · exact dotRow12_12
  · exact dotRow12_13
  · exact dotRow12_14
  · exact dotRow12_15
  · exact dotRow12_16

theorem inverse_entryTable12 :
    QuotientModel.checkInverse inverse12 (QuotientModel.residueTable entries12) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t12.inverseEntries)
    (QuotientModel.residueTable entries12) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows12 i) minorCols12
    (all_rowData12 i) all_colData12 (all_dotRow12 i)

end PrincipalNullity.FiniteChecks
