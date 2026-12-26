/- fastRattleCheck verifier soundness, machine-checked in Lean 4 core (no Mathlib).
   Model of rattle_light/trusted.py verify_cert:
   dense coefficient lists (Python uses sparse dicts; see PROOF.md gap note),
   form means dot coeffs env + const <= 0 (strict: < 0). -/

def dot : List Rat -> List Rat -> Rat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def addL : List Rat -> List Rat -> List Rat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

/-- Coefficient at index, 0 beyond list end (sparse/dense bridge:
    Python trusted.py uses sparse dicts, trailing zeros are absent). -/
def coeffAt : List Rat -> Nat -> Rat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => coeffAt xs i

def coeffsEq (xs ys : List Rat) : Prop := ∀ i, coeffAt xs i = coeffAt ys i

structure Form where
  coeffs : List Rat
  const : Rat
  strict : Bool

def eval (f : Form) (env : List Rat) : Rat := dot f.coeffs env + f.const

def sat (f : Form) (env : List Rat) : Prop :=
  if f.strict then eval f env < 0 else eval f env ≤ 0

/-- Coefficient combination Σ mᵢ · coeffs(Hᵢ), paired recursion. -/
def comboCoeffs : List Form -> List Rat -> List Rat
  | [], _ => []
  | _ :: _, [] => []
  | h :: hs, m :: ms => addL (h.coeffs.map (m * ·)) (comboCoeffs hs ms)

def comboConst : List Form -> List Rat -> Rat
  | [], _ => 0
  | _ :: _, [] => 0
  | h :: hs, m :: ms => m * h.const + comboConst hs ms

def comboEval : List Form -> List Rat -> List Rat -> Rat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | h :: hs, m :: ms, env => m * eval h env + comboEval hs ms env

def strictUsed : List Form -> List Rat -> Prop
  | [], _ => False
  | _ :: _, [] => False
  | h :: hs, m :: ms => (0 < m ∧ h.strict = true) ∨ strictUsed hs ms

/-- Verifier acceptance, mirrogrind trusted.py verify_cert. -/
def verify (hyps : List Form) (goal : Form) (mults : List Rat) : Prop :=
  mults.length = hyps.length ∧
  (∀ m ∈ mults, 0 ≤ m) ∧
  coeffsEq (comboCoeffs hyps mults) goal.coeffs ∧
  (if goal.strict then
     0 < comboConst hyps mults - goal.const ∨
     (comboConst hyps mults - goal.const = 0 ∧ strictUsed hyps mults)
   else 0 ≤ comboConst hyps mults - goal.const)

theorem dot_eq_zero_of_coeffsEq_nil (ys env : List Rat)
    (h : coeffsEq [] ys) : dot ys env = 0 := by
  induction ys generalizing env with
  | nil => rfl
  | cons y ys ih =>
    cases env with
    | nil => rfl
    | cons e env =>
      have hy : y = 0 := by
        have := h 0
        simp [coeffAt] at this
        exact this.symm
      have hrest : coeffsEq [] ys := fun i => by
        have := h (i + 1)
        simpa [coeffAt] using this
      simp only [dot, hy, ih env hrest]
      grind

theorem dot_eq_of_coeffsEq (xs ys env : List Rat) (h : coeffsEq xs ys) :
    dot xs env = dot ys env := by
  induction xs generalizing ys env with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      cases env with
      | nil => rfl
      | cons e env =>
        have hy : y = 0 := by
          have := h 0
          simp [coeffAt] at this
          exact this.symm
        have hrest : coeffsEq [] ys := fun i => by
          have := h (i + 1)
          simpa [coeffAt] using this
        simp only [dot, hy, dot_eq_zero_of_coeffsEq_nil ys env hrest]
        grind
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases env with
      | nil => rfl
      | cons e env =>
        have hx : x = 0 := by
          have := h 0
          simpa [coeffAt] using this
        have hrest : coeffsEq xs [] := fun i => by
          have := h (i + 1)
          simpa [coeffAt] using this
        simp only [dot, hx, ih [] env hrest]
        grind
    | cons y ys =>
      cases env with
      | nil => rfl
      | cons e env =>
        have hxy : x = y := by
          have := h 0
          simpa [coeffAt] using this
        have hrest : coeffsEq xs ys := fun i => by
          have := h (i + 1)
          simpa [coeffAt] using this
        simp only [dot, hxy, ih ys env hrest]

theorem dot_addL (xs ys env : List Rat) :
    dot (addL xs ys) env = dot xs env + dot ys env := by
  induction xs generalizing ys env with
  | nil => simp only [addL, dot]; grind
  | cons x xs ih =>
    cases ys with
    | nil => simp only [addL, dot]; grind
    | cons y ys =>
      cases env with
      | nil => simp only [addL, dot]; grind
      | cons e env =>
        simp only [addL, dot, ih]
        grind

theorem dot_map_mul (m : Rat) (xs env : List Rat) :
    dot (xs.map (m * ·)) env = m * dot xs env := by
  induction xs generalizing env with
  | nil => simp [dot]
  | cons x xs ih =>
    cases env with
    | nil => simp [dot]
    | cons e env => simp only [List.map_cons, dot, ih]; grind

theorem dot_combo (hyps : List Form) (mults : List Rat) (env : List Rat)
    (hlen : mults.length = hyps.length) :
    dot (comboCoeffs hyps mults) env + comboConst hyps mults
      = comboEval hyps mults env := by
  induction hyps generalizing mults with
  | nil => simp only [comboCoeffs, comboConst, comboEval, dot]; grind
  | cons h hs ih =>
    cases mults with
    | nil => simp at hlen
    | cons m ms =>
      have hlen' : ms.length = hs.length := by
        simpa using hlen
      simp only [comboCoeffs, comboConst, comboEval, dot_addL, dot_map_mul,
        ← ih ms hlen']
      simp [eval]
      grind

theorem comboEval_nonpos (hyps : List Form) (mults : List Rat) (env : List Rat)
    (hlen : mults.length = hyps.length)
    (hm : ∀ m ∈ mults, 0 ≤ m)
    (hsat : ∀ h ∈ hyps, sat h env) :
    comboEval hyps mults env ≤ 0 := by
  induction hyps generalizing mults with
  | nil => simp [comboEval]
  | cons h hs ih =>
    cases mults with
    | nil => simp at hlen
    | cons m ms =>
      have hlen' : ms.length = hs.length := by simpa using hlen
      have hm0 : 0 ≤ m := hm m (by simp)
      have hms : ∀ x ∈ ms, 0 ≤ x := fun x hx => hm x (by simp [hx])
      have hh : sat h env := hsat h (by simp)
      have hhs : ∀ x ∈ hs, sat x env := fun x hx => hsat x (by simp [hx])
      have hev : eval h env ≤ 0 := by
        unfold sat at hh
        split at hh
        · exact Rat.le_of_lt hh
        · exact hh
      have hterm : m * eval h env ≤ 0 := by
        have h := Rat.mul_nonneg hm0 (by grind : (0:Rat) ≤ -eval h env)
        grind
      simp only [comboEval]
      have := ih ms hlen' hms hhs
      grind

theorem comboEval_neg_of_strictUsed (hyps : List Form) (mults : List Rat)
    (env : List Rat)
    (hlen : mults.length = hyps.length)
    (hm : ∀ m ∈ mults, 0 ≤ m)
    (hsat : ∀ h ∈ hyps, sat h env)
    (hused : strictUsed hyps mults) :
    comboEval hyps mults env < 0 := by
  induction hyps generalizing mults with
  | nil => simp [strictUsed] at hused
  | cons h hs ih =>
    cases mults with
    | nil => simp [strictUsed] at hused
    | cons m ms =>
      have hlen' : ms.length = hs.length := by simpa using hlen
      have hm0 : 0 ≤ m := hm m (by simp)
      have hms : ∀ x ∈ ms, 0 ≤ x := fun x hx => hm x (by simp [hx])
      have hh : sat h env := hsat h (by simp)
      have hhs : ∀ x ∈ hs, sat x env := fun x hx => hsat x (by simp [hx])
      have hev : eval h env ≤ 0 := by
        unfold sat at hh
        split at hh
        · exact Rat.le_of_lt hh
        · exact hh
      have hterm : m * eval h env ≤ 0 := by
        have h := Rat.mul_nonneg hm0 (by grind : (0:Rat) ≤ -eval h env)
        grind
      simp only [comboEval]
      simp only [strictUsed] at hused
      cases hused with
      | inl huse =>
        have hev' : eval h env < 0 := by
          unfold sat at hh
          rw [huse.2] at hh
          simpa using hh
        have hterm' : m * eval h env < 0 := by
          have h := Rat.mul_pos huse.1 (by grind : (0:Rat) < -eval h env)
          grind
        have := comboEval_nonpos hs ms env hlen' hms hhs
        grind
      | inr huse =>
        have := ih ms hlen' hms hhs huse
        grind

/-- **Verifier soundness.** If verify accepts Farkas multipliers, every
    environment satisfying all hypotheses satisfies the goal. -/
theorem verify_sound (hyps : List Form) (goal : Form) (mults : List Rat)
    (hverify : verify hyps goal mults) (env : List Rat)
    (hsat : ∀ h ∈ hyps, sat h env) :
    sat goal env := by
  obtain ⟨hlen, hm, hcoeffs, hslack⟩ := hverify
  have hcombo := dot_combo hyps mults env hlen
  rw [dot_eq_of_coeffsEq _ _ env hcoeffs] at hcombo
  -- eval goal = comboEval - slack
  have hgoal : eval goal env
      = comboEval hyps mults env - (comboConst hyps mults - goal.const) := by
    simp only [eval]
    rw [← hcombo]
    grind
  have hnonpos := comboEval_nonpos hyps mults env hlen hm hsat
  unfold sat
  by_cases hg : goal.strict = true
  · rw [ite_eq_left hg]
    rw [ite_eq_left hg] at hslack
    cases hslack with
    | inl hs =>
      rw [hgoal]
      grind
    | inr hs =>
      rw [hgoal, hs.1]
      have h := comboEval_neg_of_strictUsed hyps mults env hlen hm hsat hs.2
      grind
  · have hg' : goal.strict = false := by
      cases h : goal.strict with
      | true => exact absurd h hg
      | false => rfl
    rw [ite_eq_right (by simp [hg'])]
    rw [ite_eq_right (by simp [hg'])] at hslack
    rw [hgoal]
    grind

#print axioms verify_sound
