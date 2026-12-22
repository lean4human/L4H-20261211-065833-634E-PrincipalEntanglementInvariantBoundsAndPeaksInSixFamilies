import Dot10Rows1
import Dot10Rows2
import Dot10Rows3
import Dot10Rows4
import Dot10Rows5
import Dot10Rows6

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData10 (i : Fin 17) :
    invRows10 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries i) := by
  fin_cases i
  · exact rowData10_0
  · exact rowData10_1
  · exact rowData10_2
  · exact rowData10_3
  · exact rowData10_4
  · exact rowData10_5
  · exact rowData10_6
  · exact rowData10_7
  · exact rowData10_8
  · exact rowData10_9
  · exact rowData10_10
  · exact rowData10_11
  · exact rowData10_12
  · exact rowData10_13
  · exact rowData10_14
  · exact rowData10_15
  · exact rowData10_16

private theorem all_colData10 (j : Fin 17) :
    minorCols10 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries10 k j) := by
  fin_cases j
  · exact colData10_0
  · exact colData10_1
  · exact colData10_2
  · exact colData10_3
  · exact colData10_4
  · exact colData10_5
  · exact colData10_6
  · exact colData10_7
  · exact colData10_8
  · exact colData10_9
  · exact colData10_10
  · exact colData10_11
  · exact colData10_12
  · exact colData10_13
  · exact colData10_14
  · exact colData10_15
  · exact colData10_16

private theorem all_dotRow10 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows10 i) (minorCols10 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow10_0
  · exact dotRow10_1
  · exact dotRow10_2
  · exact dotRow10_3
  · exact dotRow10_4
  · exact dotRow10_5
  · exact dotRow10_6
  · exact dotRow10_7
  · exact dotRow10_8
  · exact dotRow10_9
  · exact dotRow10_10
  · exact dotRow10_11
  · exact dotRow10_12
  · exact dotRow10_13
  · exact dotRow10_14
  · exact dotRow10_15
  · exact dotRow10_16

theorem inverse_entryTable10 :
    QuotientModel.checkInverse inverse10 (QuotientModel.residueTable entries10) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t10.inverseEntries)
    (QuotientModel.residueTable entries10) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows10 i) minorCols10
    (all_rowData10 i) all_colData10 (all_dotRow10 i)

end PrincipalNullity.FiniteChecks
