module

public import RieszChaos.ProofsB.SignCore.Sgq4A

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {M : ℕ} {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}
  {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ} {l : P → (ι × κ → ℝ) → ℝ}
variable {Δ : ι → P → (ι × κ → ℝ) → ℝ}

/-- A finite product of smooth functions on `V` is smooth on `V`. -/
theorem sgq4_finprod_smooth {V : Set (ι × κ → ℝ)} {g : ι → (ι × κ → ℝ) → ℝ} (s : Finset ι) :
    (∀ r ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (g r) V) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ r ∈ s, g r x) V := by
  induction s using Finset.induction_on with
  | empty => intro _; simpa using contDiffOn_const
  | @insert a s ha ih =>
    intro h
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih (fun r hr => h r (Finset.mem_insert_of_mem hr)))

/-- Smoothness of the functions of `SgqSt`. -/
theorem sgq4_st_smooth (hΔ : SgqFactor M U W β Δ) {S : Finset ι} {m : ℕ}
    {φ : P → (ι × κ → ℝ) → ℝ} (h : SgqSt U W β Δ S m φ) (p : P) :
    ContDiffOn ℝ (⊤ : ℕ∞) (φ p) (U p) := by
  induction h with
  | zero => exact contDiffOn_const
  | term c g hg =>
    exact sgq4_finprod_smooth Finset.univ (fun r _ => sgq4_fac_smooth hΔ (hg r) p)
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | neg _ ih => exact ih.neg
  | congr _ hc ih => exact ih.congr (fun x hx => (hc p x hx))

/-- The derivative of a finite product. -/
theorem sgq4_pd_prod (g : ι → (ι × κ → ℝ) → ℝ) {x : ι × κ → ℝ} (c : ι × κ)
    (hg : ∀ r, DifferentiableAt ℝ (g r) x) :
    sgqPd c (fun y => ∏ r, g r y) x =
      ∑ r, (∏ j ∈ Finset.univ.erase r, g j x) * sgqPd c (g r) x := by
  have hd : HasFDerivAt (fun y => ∏ r, g r y)
      (∑ r, (∏ j ∈ Finset.univ.erase r, g j x) • fderiv ℝ (g r) x) x :=
    HasFDerivAt.finsetProd (fun r _ => (hg r).hasFDerivAt)
  simp only [sgqPd]
  rw [hd.fderiv]
  simp [smul_eq_mul]

/-- The derivative of a constant function. -/
theorem sgq4_pd_const (a : ℝ) (c : ι × κ) :
    sgqPd c (fun _ : ι × κ → ℝ => a) = fun _ => 0 := by
  funext x
  simp [sgqPd]

/-- A function identically zero is in every class. -/
theorem sgq4_cl_zero (b : P → ℝ) (m : ℕ) : ∀ E : Finset ι,
    SgqCl U W b m E (fun _ _ => (0 : ℝ)) := by
  induction m with
  | zero => intro E; exact ⟨fun _ => contDiffOn_const, 0, le_refl _, fun p x _ => by simp⟩
  | succ m ih =>
    intro E
    refine ⟨⟨fun _ => contDiffOn_const, 0, le_refl _, fun p x _ => by simp⟩, fun c => ?_⟩
    show SgqCl U W b m (insert c.1 E) (fun p => sgqPd c (fun _ => (0 : ℝ)))
    simp only [sgq4_pd_const]
    exact ih (insert c.1 E)

/-- The derivative of a factor of a part, at level `m`, in the class with the scale `1`. -/
theorem sgq4_deriv_cl (w : SgqWeight U W) (hβ : ∀ p, 0 ≤ β p ∧ β p ≤ 1)
    (hΔ : SgqFactor M U W β Δ) {S : Finset ι} {m : ℕ} (hm : m + 1 ≤ M) {E : Finset ι}
    {g : P → (ι × κ → ℝ) → ℝ} (h : Sgq4Fac U W β Δ S (m + 1) E g) (c : ι × κ) :
    SgqCl U W (fun _ => 1) m (insert c.1 E) (fun p => sgqPd c (g p)) := by
  unfold Sgq4Fac at h
  rcases h with ⟨rfl, rfl⟩ | ⟨e, rfl, he, rfl⟩ | ⟨e, rfl, he, hc⟩ | ⟨hcard, hc⟩
  · show SgqCl U W (fun _ => 1) m (insert c.1 ∅) (fun p => sgqPd c (fun _ => (1 : ℝ)))
    simp only [sgq4_pd_const]
    exact sgq4_cl_zero _ m _
  · exact (hΔ.cls (m + 1) hm e).2 c
  · exact sgq0_scale w (fun p => (hβ p).2) (hc.2 c)
  · exact hc.2 c

/-- The generic product: a base class on `B` times pieces each meeting `B`. -/
theorem sgq4_prod_cl (w : SgqWeight U W) {m : ℕ} {ι' : Type*} [DecidableEq ι']
    (T : Finset ι') {B : Finset ι} {f₀ : P → (ι × κ → ℝ) → ℝ} {b₀ : P → ℝ}
    (hb₀ : ∀ p, 0 ≤ b₀ p) {F : ι' → P → (ι × κ → ℝ) → ℝ} {E : ι' → Finset ι}
    {b : ι' → P → ℝ} (hb : ∀ t p, 0 ≤ b t p) (h₀ : SgqCl U W b₀ m B f₀)
    (hE : ∀ t ∈ T, (E t ∩ B).Nonempty) (hF : ∀ t ∈ T, SgqCl U W (b t) m (E t) (F t)) :
    SgqCl U W (fun p => b₀ p * ∏ t ∈ T, b t p) m (B ∪ T.sup E)
      (fun p x => f₀ p x * ∏ t ∈ T, F t p x) := by
  revert hE hF
  induction T using Finset.induction_on with
  | empty =>
    intro _ _
    simpa using h₀
  | @insert t T ht ih =>
    intro hE hF
    have ih' := ih (fun s hs => hE s (Finset.mem_insert_of_mem hs))
      (fun s hs => hF s (Finset.mem_insert_of_mem hs))
    have hovl : ((B ∪ T.sup E) ∩ E t).Nonempty := by
      obtain ⟨x, hx⟩ := hE t (Finset.mem_insert_self t T)
      exact ⟨x, Finset.mem_inter.2 ⟨Finset.mem_union_left _ (Finset.mem_inter.1 hx).2,
        (Finset.mem_inter.1 hx).1⟩⟩
    have hprod := sgq_mul w (fun p => mul_nonneg (hb₀ p)
        (Finset.prod_nonneg fun s _ => hb s p)) (fun p => hb t p) hovl ih'
      (hF t (Finset.mem_insert_self t T))
    have hset : B ∪ (insert t T).sup E = (B ∪ T.sup E) ∪ E t := by
      simp only [Finset.sup_insert, Finset.sup_eq_union, Finset.mem_union]
      ext x
      simp only [Finset.mem_union]
      tauto
    have hsc : (fun p => b₀ p * ∏ s ∈ insert t T, b s p) =
        (fun p => b₀ p * (∏ s ∈ T, b s p) * b t p) := by
      funext p
      rw [Finset.prod_insert ht]
      ring
    have hfn : (fun p x => f₀ p x * ∏ s ∈ insert t T, F s p x) =
        (fun p x => f₀ p x * (∏ s ∈ T, F s p x) * F t p x) := by
      funext p x
      rw [Finset.prod_insert ht]
      ring
    rw [hset, hsc, hfn]
    exact hprod

end RieszChaos.ProofsB
