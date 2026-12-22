import ContractionMatrix

open scoped BigOperators Matrix

namespace PrincipalNullity

def appendedSite (p : List ℕ) (t : ℕ) : Fin (p ++ [t]).length :=
  ⟨p.length, by simp⟩

def carriedSite (p : List ℕ) (t : ℕ) (i : Fin p.length) : Fin (p ++ [t]).length :=
  ⟨i.val, by simp⟩

theorem appendedDim (p : List ℕ) (t : ℕ) :
    (p ++ [t]).get (appendedSite p t) = t := by
  simp [List.get_eq_getElem, appendedSite, List.getElem_append_right]

theorem carriedDim (p : List ℕ) (t : ℕ) (i : Fin p.length) :
    (p ++ [t]).get (carriedSite p t i) = p.get i := by
  simp [List.get_eq_getElem, carriedSite, List.getElem_append_left, i.isLt]

theorem carried_ne_appended (p : List ℕ) (t : ℕ) (i : Fin p.length) :
    carriedSite p t i ≠ appendedSite p t := by
  intro e
  exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val e)

def takePrefix (p : List ℕ) (t : ℕ) (x : Index (p ++ [t])) : Index p :=
  fun i => Fin.cast (carriedDim p t i) (x (carriedSite p t i))

def takeLast (p : List ℕ) (t : ℕ) (x : Index (p ++ [t])) : Fin t :=
  Fin.cast (appendedDim p t) (x (appendedSite p t))

def attachLast (p : List ℕ) (t : ℕ) (x : Index p) (a : Fin t) :
    Index (p ++ [t]) := fun i =>
  if h : i.val < p.length then
    Fin.cast ((carriedDim p t ⟨i.val,h⟩).symm.trans
      (congrArg ((p ++ [t]).get) (show carriedSite p t ⟨i.val,h⟩ = i from Fin.ext rfl)))
      (x ⟨i.val,h⟩)
  else
    Fin.cast ((appendedDim p t).symm.trans
      (congrArg ((p ++ [t]).get) (show appendedSite p t = i from Fin.ext (by
        have hi : i.val < p.length + 1 := by simpa using i.isLt
        change p.length = i.val
        omega)))) a

@[simp] theorem takePrefix_attachLast (p : List ℕ) (t : ℕ) (x : Index p) (a : Fin t) :
    takePrefix p t (attachLast p t x a) = x := by
  funext i
  apply Fin.ext
  dsimp [takePrefix, attachLast, carriedSite]
  rw [dite_eq_left i.isLt]
  rfl

@[simp] theorem takeLast_attachLast (p : List ℕ) (t : ℕ) (x : Index p) (a : Fin t) :
    takeLast p t (attachLast p t x a) = a := by
  apply Fin.ext
  dsimp [takeLast, attachLast, appendedSite]
  rw [dite_eq_right (Nat.lt_irrefl p.length)]
  rfl

@[simp] theorem takePrefix_updateLast (p : List ℕ) (t : ℕ) (x : Index (p ++ [t]))
    (a : Fin t) :
    takePrefix p t
        (Function.update x (appendedSite p t) (Fin.cast (appendedDim p t).symm a)) =
      takePrefix p t x := by
  funext i
  rw [takePrefix, takePrefix, Function.update_of_ne (carried_ne_appended p t i)]

@[simp] theorem takeLast_updateLast (p : List ℕ) (t : ℕ) (x : Index (p ++ [t]))
    (a : Fin t) :
    takeLast p t
        (Function.update x (appendedSite p t) (Fin.cast (appendedDim p t).symm a)) = a := by
  apply Fin.ext
  simp [takeLast]

@[simp] theorem takePrefix_updatePrefix (p : List ℕ) (t : ℕ) (x : Index (p ++ [t]))
    (i : Fin p.length) (a : Fin (p.get i)) :
    takePrefix p t (Function.update x (carriedSite p t i)
        (Fin.cast (carriedDim p t i).symm a)) = Function.update (takePrefix p t x) i a := by
  funext j
  by_cases h : j = i
  · subst j
    apply Fin.ext
    simp [takePrefix]
  · have h' : carriedSite p t j ≠ carriedSite p t i := by
      intro he
      exact h (Fin.ext (by simpa [carriedSite] using congrArg Fin.val he))
    simp [takePrefix, Function.update_of_ne h, Function.update_of_ne h']

@[simp] theorem takeLast_updatePrefix (p : List ℕ) (t : ℕ) (x : Index (p ++ [t]))
    (i : Fin p.length) (a : Fin (p.get i)) :
    takeLast p t (Function.update x (carriedSite p t i)
        (Fin.cast (carriedDim p t i).symm a)) = takeLast p t x := by
  simp [takeLast, Function.update_of_ne (Ne.symm (carried_ne_appended p t i))]

def appendedRow (p : List ℕ) (t : ℕ) (ab : Fin t × Fin t) : Row (p ++ [t]) :=
  ⟨appendedSite p t, Fin.cast (appendedDim p t).symm ab.1,
    Fin.cast (appendedDim p t).symm ab.2⟩

def carriedRow (p : List ℕ) (t : ℕ) (r : Row p) : Row (p ++ [t]) :=
  ⟨carriedSite p t r.1, Fin.cast (carriedDim p t r.1).symm r.2.1,
    Fin.cast (carriedDim p t r.1).symm r.2.2⟩

def labelledState (p : List ℕ) {t b : ℕ} (X : Matrix (Fin (t+b)) (Fin t) ℤ)
    (encode : Index p → Fin (t+b)) (x : Index (p ++ [t])) : ℤ :=
  X (encode (takePrefix p t x)) (takeLast p t x)

def labelledColumn (p : List ℕ) {t b : ℕ} (decode : Fin (t+b) → Index p)
    (uk : Fin (t+b) × Fin t) : Index (p ++ [t]) :=
  attachLast p t (decode uk.1) uk.2

theorem matrix_appendedRow_labelledColumn (p : List ℕ) {t b : ℕ}
    (X : Matrix (Fin (t+b)) (Fin t) ℤ) (encode : Index p → Fin (t+b))
    (decode : Fin (t+b) → Index p) (h : ∀ u, encode (decode u) = u)
    (ab : Fin t × Fin t) (uk : Fin (t+b) × Fin t) :
    contractionMatrix (p ++ [t]) (labelledState p X encode) (appendedRow p t ab)
      (labelledColumn p decode uk) = if uk.2 = ab.2 then X uk.1 ab.1 else 0 := by
  rw [contractionMatrix_apply]
  change (if attachLast p t (decode uk.1) uk.2 (appendedSite p t) =
        Fin.cast (appendedDim p t).symm ab.2 then _ else _) = _
  have ht : (attachLast p t (decode uk.1) uk.2) (appendedSite p t) =
      Fin.cast (appendedDim p t).symm ab.2 ↔ uk.2 = ab.2 := by
    constructor
    · intro he
      have he' := congrArg (Fin.cast (appendedDim p t)) he
      have hEq : takeLast p t (attachLast p t (decode uk.1) uk.2) = ab.2 :=
        Fin.ext (congrArg Fin.val he')
      rw [takeLast_attachLast] at hEq
      exact hEq
    · intro he
      apply Fin.ext
      have hv := congrArg Fin.val (takeLast_attachLast p t (decode uk.1) uk.2)
      exact hv.trans (congrArg Fin.val he)
  simp only [ht, appendedRow, labelledColumn, labelledState, takePrefix_updateLast,
    takeLast_updateLast, takePrefix_attachLast, h]

theorem matrix_carriedRow_labelledColumn (p : List ℕ) {t b : ℕ}
    (X : Matrix (Fin (t+b)) (Fin t) ℤ) (encode : Index p → Fin (t+b))
    (decode : Fin (t+b) → Index p) (r : Row p) (uk : Fin (t+b) × Fin t) :
    contractionMatrix (p ++ [t]) (labelledState p X encode) (carriedRow p t r)
      (labelledColumn p decode uk) =
    if decode uk.1 r.1 = r.2.2 then
      X (encode (Function.update (decode uk.1) r.1 r.2.1)) uk.2 else 0 := by
  rw [contractionMatrix_apply]
  have ht : (attachLast p t (decode uk.1) uk.2) (carriedSite p t r.1) =
      Fin.cast (carriedDim p t r.1).symm r.2.2 ↔ decode uk.1 r.1 = r.2.2 := by
    constructor
    · intro he
      have he' := congrArg (Fin.cast (carriedDim p t r.1)) he
      have hEq : takePrefix p t (attachLast p t (decode uk.1) uk.2) r.1 = r.2.2 :=
        Fin.ext (congrArg Fin.val he')
      rw [takePrefix_attachLast] at hEq
      exact hEq
    · intro he
      apply Fin.ext
      have hv := congrArg Fin.val (congrFun (takePrefix_attachLast p t (decode uk.1) uk.2) r.1)
      exact hv.trans (congrArg Fin.val he)
  simp only [carriedRow, labelledColumn, ht, labelledState, takePrefix_updatePrefix,
    takeLast_updatePrefix, takePrefix_attachLast, takeLast_attachLast]

end PrincipalNullity
