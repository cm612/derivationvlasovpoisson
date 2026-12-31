module

public import RieszChaos.ProofsB.SignCore.SgeFactorChain
public import RieszChaos.ProofsB.SignCore.SgeVolume

/-! # Endpoint symbol differences and their own-block derivative gain -/

@[expose] public section

open Set Finset Function
open scoped ContDiff

namespace RieszChaos.ProofsB

variable {ι κ P X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
  {β : P → ℝ} {M : ℕ}

/-- The S-2 majorant after identifying the endpoint label with its block. -/
def SgeFactorPath (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ)
    (M : ℕ) (e : ι) (F : P → (ι × κ → ℝ) → X) : Prop :=
  (∀ p, ContDiffOn ℝ ∞ (F p) (U p)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m, 0 < m → m ≤ M+1 → ∀ a : Fin m → ι × κ,
      ∀ p x, x ∈ U p →
      ‖iteratedFDeriv ℝ m (F p) x (fun i => Pi.single (a i) 1)‖ ≤
        B * W p (insert e (sgeDirLabels a)) x

/-- Symbol data after normalization and conversion from scaled phase. All
positive-order outer derivatives gain the scale beta. -/
def SgeFactorOuter (U : P → Set (ι × κ → ℝ)) (β : P → ℝ) (M : ℕ)
    (F : P → (ι × κ → ℝ) → X) (G : P → X → ℝ) : Prop :=
  (∀ p, ContDiff ℝ ∞ (G p)) ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p x, x ∈ U p → |G p (F p x)| ≤ A ∧
      ∀ m, 0 < m → m ≤ M+1 → ‖iteratedFDeriv ℝ m (G p) (F p x)‖ ≤ A * β p

private theorem sge_factor_comp_endpoint (w : SgqWeight U W) (hβ : ∀ p, 0 ≤ β p)
    {e : ι} {F : P → (ι × κ → ℝ) → X} {G : P → X → ℝ}
    (hF : SgeFactorPath U W M e F) (hG : SgeFactorOuter U β M F G)
    {n : ℕ} (hn : 0 < n) (hnM : n ≤ M+1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin n → ι × κ, ∀ p x, x ∈ U p →
      |iteratedFDeriv ℝ n (G p ∘ F p) x (fun i => Pi.single (a i) 1)| ≤
        C * β p * W p (insert e (sgeDirLabels a)) x := by
  obtain ⟨hsF,B,hB,hinner⟩ := hF
  obtain ⟨hsG,A,hA,houter⟩ := hG
  obtain ⟨C,hC,hc⟩ := sge_factor_comp_bound w e hn hB
    (β := fun p => A * β p) (fun p => mul_nonneg hA (hβ p))
    (fun p x hx => ((hsF p).contDiffAt ((w.isOpen p).mem_nhds hx)).of_le (by simp))
    (fun p x hx => (hsG p).contDiffAt.of_le (by simp))
    (fun m hm hmn a => hinner m hm (hmn.trans hnM) a)
    (fun m hm hmn p x hx => (houter p x hx).2 m hm (hmn.trans hnM))
  refine ⟨C*A, mul_nonneg hC hA, fun a p x hx => ?_⟩
  simpa only [Real.norm_eq_abs, mul_assoc] using hc a p x hx

theorem sge_factor_difference (w : SgqWeight U W) (hβ : ∀ p, 0 ≤ β p ∧ β p ≤ 1)
    {F₁ F₂ : ι → P → (ι × κ → ℝ) → X} {G : ι → P → X → ℝ}
    (hF₁ : ∀ e, SgeFactorPath U W M e (F₁ e))
    (hF₂ : ∀ e, SgeFactorPath U W M e (F₂ e))
    (hG₁ : ∀ e, SgeFactorOuter U β M (F₁ e) (G e))
    (hG₂ : ∀ e, SgeFactorOuter U β M (F₂ e) (G e)) :
    SgqFactor M U W β (fun e p x => G e p (F₁ e p x) - G e p (F₂ e p x)) := by
  let Δ (e : ι) (p : P) (x : ι × κ → ℝ) := G e p (F₁ e p x) - G e p (F₂ e p x)
  have hs (e : ι) (p : P) : ContDiffOn ℝ ∞ (Δ e p) (U p) :=
    ((hG₁ e).1 p |>.comp_contDiffOn ((hF₁ e).1 p)).sub
      ((hG₂ e).1 p |>.comp_contDiffOn ((hF₂ e).1 p))
  have hpos (e : ι) (n : ℕ) (hn : 0 < n) (hnM : n ≤ M+1) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin n → ι × κ, ∀ p x, x ∈ U p →
        |iteratedFDeriv ℝ n (Δ e p) x (fun i => Pi.single (a i) 1)| ≤
          C * β p * W p (insert e (sgeDirLabels a)) x := by
    obtain ⟨C,hC,hc⟩ := sge_factor_comp_endpoint w (fun p => (hβ p).1) (hF₁ e) (hG₁ e) hn hnM
    obtain ⟨D,hD,hd⟩ := sge_factor_comp_endpoint w (fun p => (hβ p).1) (hF₂ e) (hG₂ e) hn hnM
    refine ⟨C+D,add_nonneg hC hD,fun a p x hx => ?_⟩
    have ha := ((hG₁ e).1 p |>.comp_contDiffOn ((hF₁ e).1 p)).contDiffAt ((w.isOpen p).mem_nhds hx)
    have hb := ((hG₂ e).1 p |>.comp_contDiffOn ((hF₂ e).1 p)).contDiffAt ((w.isOpen p).mem_nhds hx)
    change |iteratedFDeriv ℝ n ((G e p ∘ F₁ e p) - (G e p ∘ F₂ e p)) x _| ≤ _
    rw [iteratedFDeriv_sub_apply (ha.of_le (by simp)) (hb.of_le (by simp))]
    exact (abs_sub _ _).trans ((add_le_add (hc a p x hx) (hd a p x hx)).trans_eq (by ring))
  constructor
  · intro m hm e
    refine sge_jets_cl w.isOpen ⟨hs e, fun j hj a => ?_⟩
    by_cases hj₀ : j = 0
    · subst j
      obtain ⟨A,hA,hAb⟩ := (hG₁ e).2
      obtain ⟨B,hB,hBb⟩ := (hG₂ e).2
      refine ⟨A+B,add_nonneg hA hB,fun p x hx => ?_⟩
      simpa only [iteratedFDeriv_zero_apply, Finset.univ_eq_empty, Finset.image_empty,
        Finset.union_empty, w.one p e x hx, mul_one] using
        (abs_sub _ _).trans (add_le_add (hAb p x hx).1 (hBb p x hx).1)
    · obtain ⟨C,hC,hc⟩ := hpos e j (by omega) (by omega)
      refine ⟨C,hC,fun p x hx => (hc a p x hx).trans ?_⟩
      rw [← Finset.singleton_union]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ p).2 hC) (w.nonneg _ _ _)
  · intro m hm e d
    refine sge_jets_cl w.isOpen ⟨?_, fun j hj a => ?_⟩
    · intro p
      let L : ((ι × κ → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply (𝕜 := ℝ) (E' := ι × κ → ℝ) (Fₗ' := ℝ) (Pi.single (e,d) 1)
      exact L.contDiff.comp_contDiffOn ((contDiffOn_infty_iff_fderiv_of_isOpen (w.isOpen p)).mp (hs e p)).2
    · obtain ⟨C,hC,hc⟩ := hpos e (j+1) (by omega) (by omega)
      refine ⟨C,hC,fun p x hx => ?_⟩
      rw [sge_pd_iterated ((hs e p).contDiffAt ((w.isOpen p).mem_nhds hx))]
      have he : insert e (sgeDirLabels (Fin.snoc a (e,d))) =
          {e} ∪ Finset.univ.image (fun i => (a i).1) := by
        ext u
        simp only [sgeDirLabels, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_union, Finset.mem_singleton, Fin.exists_iff_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last]
        tauto
      exact he ▸ hc (Fin.snoc a (e,d)) p x hx

#print axioms sge_factor_comp_endpoint
#print axioms sge_factor_difference

end RieszChaos.ProofsB
