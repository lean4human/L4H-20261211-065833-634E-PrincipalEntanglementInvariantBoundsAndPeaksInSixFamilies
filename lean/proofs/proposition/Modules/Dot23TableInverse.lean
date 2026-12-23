import Dot23Rows1
import Dot23Rows2
import Dot23Rows3

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData23 (i : Fin 17) :
    invRows23 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries i) := by
  fin_cases i
  · exact rowData23_0
  · exact rowData23_1
  · exact rowData23_2
  · exact rowData23_3
  · exact rowData23_4
  · exact rowData23_5
  · exact rowData23_6
  · exact rowData23_7
  · exact rowData23_8
  · exact rowData23_9
  · exact rowData23_10
  · exact rowData23_11
  · exact rowData23_12
  · exact rowData23_13
  · exact rowData23_14
  · exact rowData23_15
  · exact rowData23_16

private theorem all_colData23 (j : Fin 17) :
    minorCols23 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries23 k j) := by
  fin_cases j
  · exact colData23_0
  · exact colData23_1
  · exact colData23_2
  · exact colData23_3
  · exact colData23_4
  · exact colData23_5
  · exact colData23_6
  · exact colData23_7
  · exact colData23_8
  · exact colData23_9
  · exact colData23_10
  · exact colData23_11
  · exact colData23_12
  · exact colData23_13
  · exact colData23_14
  · exact colData23_15
  · exact colData23_16

private theorem all_dotRow23 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows23 i) (minorCols23 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow23_0
  · exact dotRow23_1
  · exact dotRow23_2
  · exact dotRow23_3
  · exact dotRow23_4
  · exact dotRow23_5
  · exact dotRow23_6
  · exact dotRow23_7
  · exact dotRow23_8
  · exact dotRow23_9
  · exact dotRow23_10
  · exact dotRow23_11
  · exact dotRow23_12
  · exact dotRow23_13
  · exact dotRow23_14
  · exact dotRow23_15
  · exact dotRow23_16

theorem inverse_entryTable23 :
    QuotientModel.checkInverse inverse23 (QuotientModel.residueTable entries23) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t23.inverseEntries)
    (QuotientModel.residueTable entries23) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows23 i) minorCols23
    (all_rowData23 i) all_colData23 (all_dotRow23 i)

end PrincipalNullity.FiniteChecks
