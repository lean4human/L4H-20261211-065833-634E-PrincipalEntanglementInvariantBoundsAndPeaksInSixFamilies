import Dot18Rows1
import Dot18Rows2
import Dot18Rows3

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData18 (i : Fin 17) :
    invRows18 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries i) := by
  fin_cases i
  · exact rowData18_0
  · exact rowData18_1
  · exact rowData18_2
  · exact rowData18_3
  · exact rowData18_4
  · exact rowData18_5
  · exact rowData18_6
  · exact rowData18_7
  · exact rowData18_8
  · exact rowData18_9
  · exact rowData18_10
  · exact rowData18_11
  · exact rowData18_12
  · exact rowData18_13
  · exact rowData18_14
  · exact rowData18_15
  · exact rowData18_16

private theorem all_colData18 (j : Fin 17) :
    minorCols18 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries18 k j) := by
  fin_cases j
  · exact colData18_0
  · exact colData18_1
  · exact colData18_2
  · exact colData18_3
  · exact colData18_4
  · exact colData18_5
  · exact colData18_6
  · exact colData18_7
  · exact colData18_8
  · exact colData18_9
  · exact colData18_10
  · exact colData18_11
  · exact colData18_12
  · exact colData18_13
  · exact colData18_14
  · exact colData18_15
  · exact colData18_16

private theorem all_dotRow18 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows18 i) (minorCols18 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow18_0
  · exact dotRow18_1
  · exact dotRow18_2
  · exact dotRow18_3
  · exact dotRow18_4
  · exact dotRow18_5
  · exact dotRow18_6
  · exact dotRow18_7
  · exact dotRow18_8
  · exact dotRow18_9
  · exact dotRow18_10
  · exact dotRow18_11
  · exact dotRow18_12
  · exact dotRow18_13
  · exact dotRow18_14
  · exact dotRow18_15
  · exact dotRow18_16

theorem inverse_entryTable18 :
    QuotientModel.checkInverse inverse18 (QuotientModel.residueTable entries18) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t18.inverseEntries)
    (QuotientModel.residueTable entries18) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows18 i) minorCols18
    (all_rowData18 i) all_colData18 (all_dotRow18 i)

end PrincipalNullity.FiniteChecks
