module
public import RepulsiveChaos.Stress.Pressure.Defs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

theorem pressure_actionFamily_le {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (hd : d=1 ∨ d=2) (H s : ℝ) (hH : speedScale p H)
    (c : FrameTests d) (hc : c.Valid) :
    actionFamily p a P H s c ≤ stressJ p a s := by
  unfold stressJ
  apply le_trans (le_sSup ?_) (le_add_left (le_refl _))
  exact ⟨d, hd, P, H, c, hH, hc, rfl⟩

theorem pressure_frameActionSup_le {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (hd : d=1 ∨ d=2) (H s : ℝ) (hH : speedScale p H)
    (b : Frame) : frameActionSup p a P H s b ≤ stressJ p a s := by
  apply sSup_le
  rintro M ⟨φ, hφ, rfl⟩
  let c : FrameTests d := ⟨{b}, fun _ => φ⟩
  have hc : c.Valid := fun _ _ => hφ
  simpa [actionFamily, c] using pressure_actionFamily_le p a P hd H s hH c hc

theorem pressure_frameActionSup_ne_top {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (hd : d=1 ∨ d=2) (H s : ℝ) (hH : speedScale p H)
    (b : Frame) (hJ : stressJ p a s < ⊤) :
    frameActionSup p a P H s b ≠ ⊤ :=
  ne_of_lt ((pressure_frameActionSup_le p a P hd H s hH b).trans_lt hJ)

/-- The finite choice of one admissible test in each bin retains the full joint
supremum, rather than bounding every bin separately by J. -/
theorem pressure_action_sum_le {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (hd : d=1 ∨ d=2) (H s : ℝ) (hH : speedScale p H)
    (S : Finset Frame) :
    (∑ b ∈ S, frameActionSup p a P H s b) ≤ stressJ p a s := by
  classical
  suffices h : ∀ (S : Finset Frame) (B : ℝ≥0∞),
      (∀ c : FrameTests d, c.frames = S → c.Valid →
        actionFamily p a P H s c ≤ B) →
      (∑ b ∈ S, frameActionSup p a P H s b) ≤ B by
    exact h S _ (fun c _ hc => pressure_actionFamily_le p a P hd H s hH c hc)
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b S hb ih =>
    intro B hB
    rw [Finset.sum_insert hb]
    have hz : AdmissibleTest (fun _ : Space (d+1) => (0 : ℝ)) := by
      refine ⟨?_, contDiff_const, 0, le_rfl, ?_⟩
      · unfold ConvexLip
        constructor
        · exact convexOn_const _ convex_univ
        · exact LipschitzWith.const' _
      · intro x
        simp
    have hne : {M | ∃ φ : Space (d+1) → ℝ, AdmissibleTest φ ∧
        M=actionFrame p a P H s b φ}.Nonempty :=
      ⟨_, ⟨_, hz, rfl⟩⟩
    rw [frameActionSup, ENNReal.sSup_add hne]
    apply iSup_le
    intro M
    apply iSup_le
    rintro ⟨φ, hφ, rfl⟩
    rw [add_comm]
    -- use add-residuation via the supremum of all admissible choices on S
    let B' : ℝ≥0∞ := sSup {v | ∃ c : FrameTests d,
        c.frames=S ∧ c.Valid ∧ v=actionFamily p a P H s c}
    have hS : (∑ b ∈ S, frameActionSup p a P H s b) ≤ B' :=
      ih B' (fun c he hc => le_sSup ⟨c,he,hc,rfl⟩)
    have hne' : {v | ∃ c : FrameTests d,
        c.frames=S ∧ c.Valid ∧ v=actionFamily p a P H s c}.Nonempty := by
      let c : FrameTests d := ⟨S, fun _ _ => 0⟩
      exact ⟨_, c, rfl, (fun _ _ => hz), rfl⟩
    apply (add_le_add_left hS _).trans
    dsimp [B']
    rw [ENNReal.sSup_add hne']
    apply iSup_le
    intro v
    apply iSup_le
    rintro ⟨c, hcs, hc, rfl⟩
    let c' : FrameTests d := ⟨insert b S, fun j => if j=b then φ else c.test j⟩
    have hc' : c'.Valid := by
      intro j hj
      by_cases he : j=b
      · simp [c', he, hφ]
      · have hj' : j ∈ S := (Finset.mem_insert.mp hj).resolve_left he
        simpa [c', he] using hc j (hcs ▸ hj')
    have heq : actionFamily p a P H s c' =
        actionFrame p a P H s b φ + actionFamily p a P H s c := by
      simp only [actionFamily, c', Finset.sum_insert hb, hcs]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp [show j ≠ b from fun hjb => hb (hjb ▸ hj)]
    rw [add_comm, ← heq]
    exact hB c' rfl hc'

theorem pressure_action_tsum_le {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (hd : d=1 ∨ d=2) (H s : ℝ) (hH : speedScale p H) :
    (∑' b : Frame, frameActionSup p a P H s b) ≤ stressJ p a s := by
  rw [tsum_eq_iSup_sum]
  exact iSup_le (pressure_action_sum_le p a P hd H s hH)

end RepulsiveChaos
