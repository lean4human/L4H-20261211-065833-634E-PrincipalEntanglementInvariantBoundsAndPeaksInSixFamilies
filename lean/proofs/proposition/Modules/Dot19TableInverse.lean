import Dot19Rows1
import Dot19Rows2
import Dot19Rows3

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData19 (i : Fin 17) :
    invRows19 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries i) := by
  fin_cases i
  · exact rowData19_0
  · exact rowData19_1
  · exact rowData19_2
  · exact rowData19_3
  · exact rowData19_4
  · exact rowData19_5
  · exact rowData19_6
  · exact rowData19_7
  · exact rowData19_8
  · exact rowData19_9
  · exact rowData19_10
  · exact rowData19_11
  · exact rowData19_12
  · exact rowData19_13
  · exact rowData19_14
  · exact rowData19_15
  · exact rowData19_16

private theorem all_colData19 (j : Fin 17) :
    minorCols19 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries19 k j) := by
  fin_cases j
  · exact colData19_0
  · exact colData19_1
  · exact colData19_2
  · exact colData19_3
  · exact colData19_4
  · exact colData19_5
  · exact colData19_6
  · exact colData19_7
  · exact colData19_8
  · exact colData19_9
  · exact colData19_10
  · exact colData19_11
  · exact colData19_12
  · exact colData19_13
  · exact colData19_14
  · exact colData19_15
  · exact colData19_16

private theorem all_dotRow19 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows19 i) (minorCols19 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow19_0
  · exact dotRow19_1
  · exact dotRow19_2
  · exact dotRow19_3
  · exact dotRow19_4
  · exact dotRow19_5
  · exact dotRow19_6
  · exact dotRow19_7
  · exact dotRow19_8
  · exact dotRow19_9
  · exact dotRow19_10
  · exact dotRow19_11
  · exact dotRow19_12
  · exact dotRow19_13
  · exact dotRow19_14
  · exact dotRow19_15
  · exact dotRow19_16

theorem inverse_entryTable19 :
    QuotientModel.checkInverse inverse19 (QuotientModel.residueTable entries19) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t19.inverseEntries)
    (QuotientModel.residueTable entries19) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows19 i) minorCols19
    (all_rowData19 i) all_colData19 (all_dotRow19 i)

end PrincipalNullity.FiniteChecks
