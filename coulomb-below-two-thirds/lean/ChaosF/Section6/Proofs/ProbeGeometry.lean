module
public import ChaosF.Section6.Proofs.ProbeCondition
public import ChaosF.Section6.Proofs.ProbeNearIdentity

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem probe_glue_first {N n : ℕ} (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos) (e : Fin n) :
    glue M ξ ω (M e).1 = clip (ω e).1 := by
  classical
  unfold glue
  rw [dif_pos (show ∃ d, (M e).1 = (M d).1 from ⟨e,rfl⟩)]
  let h : ∃ d, (M e).1 = (M d).1 := ⟨e,rfl⟩
  change clip (ω h.choose).1 = clip (ω e).1
  have he : Sum.inl e = (Sum.inl h.choose : Fin n ⊕ Fin n) := hM h.choose_spec
  exact congrArg (fun d => clip (ω d).1) (Sum.inl.inj he).symm

theorem probe_glue_second {N n : ℕ} (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos) (e : Fin n) :
    glue M ξ ω (M e).2 = clip (ω e).2 := by
  classical
  unfold glue
  split_ifs with h h'
  · have he : Sum.inr e = (Sum.inl h.choose : Fin n ⊕ Fin n) := hM h.choose_spec
    cases he
  · have he : Sum.inr e = (Sum.inr h'.choose : Fin n ⊕ Fin n) := hM h'.choose_spec
    exact congrArg (fun d => clip (ω d).2) (Sum.inr.inj he).symm
  · exact (h' ⟨e,rfl⟩).elim

theorem probe_unflat_diff {ι : Type*} [Fintype ι] (X Y : ι × Fin 3 → ℝ) (i : ι) :
    ‖probeUnflat X i - probeUnflat Y i‖ ≤ 2*‖X-Y‖ := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have hh (k : Fin 3) : ‖(probeUnflat X i-probeUnflat Y i).ofLp k‖ ≤ ‖X-Y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg (X-Y))).mp le_rfl (i,k)
  calc
    _ ≤ ∑ k : Fin 3, ‖X-Y‖^2 := Finset.sum_le_sum fun k _ => by gcongr; exact hh k
    _ = 3*‖X-Y‖^2 := by simp
    _ ≤ _ := by nlinarith [sq_nonneg ‖X-Y‖]

theorem probe_glued_diff {N n : ℕ} (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (p : Fin n → Prop) [DecidablePred p]
    (u : {e // ¬p e} → Pos) (v : Fin n → Pos) (X Y : {e // p e} × Fin 3 → ℝ)
    (hx : ∀ e, ‖probeUnflat X e‖ ≤ 1) (hy : ∀ e, ‖probeUnflat Y e‖ ≤ 1)
    (hR : 0 < scRf N) :
    ∀ l, ‖shift Zh (glue M ξ (probeAssemble p (probeUnflat X) u v)) l -
      shift Zh (glue M ξ (probeAssemble p (probeUnflat Y) u v)) l‖ ≤
      min (2*scRf N) (2*scRf N*‖X-Y‖) := by
  classical
  intro l
  have hshift (a b : Fin N → Pos) : ‖shift Zh a l-shift Zh b l‖ = scRf N*‖b l-a l‖ := by
    rw [shift,shift,Prod.norm_def]
    simp only [Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_left (norm_nonneg _)]
    rw [show (Zh l).1-scRf N • a l-((Zh l).1-scRf N • b l)=scRf N • (b l-a l) by rw [smul_sub]; abel,
      norm_smul,Real.norm_of_nonneg hR.le]
  rw [hshift]
  unfold glue
  split_ifs with h₁ h₂
  · by_cases hp : p h₁.choose
    · simp only [probeAssemble,dif_pos hp,clip,if_pos (hx _),if_pos (hy _)]
      apply le_min
      · calc
          _ ≤ scRf N*(‖probeUnflat Y ⟨h₁.choose,hp⟩‖+‖probeUnflat X ⟨h₁.choose,hp⟩‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) hR.le
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hx ⟨h₁.choose,hp⟩) hR.le,mul_le_mul_of_nonneg_left (hy ⟨h₁.choose,hp⟩) hR.le]
      · rw [norm_sub_rev]
        exact (mul_le_mul_of_nonneg_left (probe_unflat_diff X Y ⟨h₁.choose,hp⟩) hR.le).trans_eq (by ring)
    · simp [probeAssemble,hp]
      exact ⟨by positivity,by positivity⟩
  · simp [probeAssemble]
    exact ⟨by positivity,by positivity⟩
  · simp
    exact ⟨by positivity,by positivity⟩

end ChaosF.Proofs
