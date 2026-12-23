import Dot20Rows1
import Dot20Rows2
import Dot20Rows3

namespace PrincipalNullity.FiniteChecks

private theorem all_rowData20 (i : Fin 17) :
    invRows20 i = List.ofFn (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries i) := by
  fin_cases i
  · exact rowData20_0
  · exact rowData20_1
  · exact rowData20_2
  · exact rowData20_3
  · exact rowData20_4
  · exact rowData20_5
  · exact rowData20_6
  · exact rowData20_7
  · exact rowData20_8
  · exact rowData20_9
  · exact rowData20_10
  · exact rowData20_11
  · exact rowData20_12
  · exact rowData20_13
  · exact rowData20_14
  · exact rowData20_15
  · exact rowData20_16

private theorem all_colData20 (j : Fin 17) :
    minorCols20 j = List.ofFn (fun k : Fin 17 => QuotientModel.natEntry entries20 k j) := by
  fin_cases j
  · exact colData20_0
  · exact colData20_1
  · exact colData20_2
  · exact colData20_3
  · exact colData20_4
  · exact colData20_5
  · exact colData20_6
  · exact colData20_7
  · exact colData20_8
  · exact colData20_9
  · exact colData20_10
  · exact colData20_11
  · exact colData20_12
  · exact colData20_13
  · exact colData20_14
  · exact colData20_15
  · exact colData20_16

private theorem all_dotRow20 (i : Fin 17) :
    ∀ j : Fin 17, ((List.zipWith (· * ·) (invRows20 i) (minorCols20 j)).sum) % 101 =
      if i = j then 1 else 0 := by
  fin_cases i
  · exact dotRow20_0
  · exact dotRow20_1
  · exact dotRow20_2
  · exact dotRow20_3
  · exact dotRow20_4
  · exact dotRow20_5
  · exact dotRow20_6
  · exact dotRow20_7
  · exact dotRow20_8
  · exact dotRow20_9
  · exact dotRow20_10
  · exact dotRow20_11
  · exact dotRow20_12
  · exact dotRow20_13
  · exact dotRow20_14
  · exact dotRow20_15
  · exact dotRow20_16

theorem inverse_entryTable20 :
    QuotientModel.checkInverse inverse20 (QuotientModel.residueTable entries20) = true := by
  change QuotientModel.checkInverse
    (QuotientModel.residueTable QuotientWitness.f2223_t20.inverseEntries)
    (QuotientModel.residueTable entries20) = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  apply QuotientModel.checkInverseRow_of_nat
  exact QuotientModel.natProductRow_of_list _ _ i (invRows20 i) minorCols20
    (all_rowData20 i) all_colData20 (all_dotRow20 i)

end PrincipalNullity.FiniteChecks
