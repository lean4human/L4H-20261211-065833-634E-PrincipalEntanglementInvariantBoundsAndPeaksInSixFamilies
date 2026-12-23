import Dot15Rows1
import Dot15Rows2
import Dot15Rows3

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData15 (i : Fin 17) :
    invRows15 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries i) := by
  fin_cases i
  · exact rowData15_0
  · exact rowData15_1
  · exact rowData15_2
  · exact rowData15_3
  · exact rowData15_4
  · exact rowData15_5
  · exact rowData15_6
  · exact rowData15_7
  · exact rowData15_8
  · exact rowData15_9
  · exact rowData15_10
  · exact rowData15_11
  · exact rowData15_12
  · exact rowData15_13
  · exact rowData15_14
  · exact rowData15_15
  · exact rowData15_16

private theorem all_colData15 (j : Fin 17) :
    minorCols15 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries15 k j) := by
  fin_cases j
  · exact colData15_0
  · exact colData15_1
  · exact colData15_2
  · exact colData15_3
  · exact colData15_4
  · exact colData15_5
  · exact colData15_6
  · exact colData15_7
  · exact colData15_8
  · exact colData15_9
  · exact colData15_10
  · exact colData15_11
  · exact colData15_12
  · exact colData15_13
  · exact colData15_14
  · exact colData15_15
  · exact colData15_16

private theorem all_dotRow15 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows15 i) (minorCols15 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow15_0
  · exact dotRow15_1
  · exact dotRow15_2
  · exact dotRow15_3
  · exact dotRow15_4
  · exact dotRow15_5
  · exact dotRow15_6
  · exact dotRow15_7
  · exact dotRow15_8
  · exact dotRow15_9
  · exact dotRow15_10
  · exact dotRow15_11
  · exact dotRow15_12
  · exact dotRow15_13
  · exact dotRow15_14
  · exact dotRow15_15
  · exact dotRow15_16

theorem inverse_entryTable15 :
    QuotientModel.checkInverse inverse15 (QuotientModel.residueTable entries15) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t15.inverseEntries)
    (QuotientModel.residueTable entries15) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows15 i) minorCols15
    (all_rowData15 i) all_colData15 (all_dotRow15 i)

end PrincipalNullity.FiniteChecks
