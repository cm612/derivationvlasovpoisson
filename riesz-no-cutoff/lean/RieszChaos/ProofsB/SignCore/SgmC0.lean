module

public import RieszChaos.ProofsB.SignCore.SgqDefs

/-! Step 0 of A5: composition of the Q-classes with a map of parameters.
Restriction to larger `N₀` is the case `g` = the inclusion of parameters. -/

@[expose] public section
namespace RieszChaos.ProofsB

variable {ι κ P P' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sgmc_cl_comp (g : P' → P) {U : P → Set (ι × κ → ℝ)}
    {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {b : P → ℝ} {f : P → (ι × κ → ℝ) → ℝ} :
    ∀ {m : ℕ} {E : Finset ι}, SgqCl U W b m E f →
      SgqCl (fun q => U (g q)) (fun q => W (g q)) (fun q => b (g q)) m E (fun q => f (g q))
  | 0, E, h => by
    obtain ⟨hs, C, hC0, hC⟩ := h
    exact ⟨fun q => hs (g q), C, hC0, fun q x hx => hC (g q) x hx⟩
  | m + 1, E, h => by
    obtain ⟨⟨hs, C, hC0, hC⟩, hd⟩ := h
    exact ⟨⟨fun q => hs (g q), C, hC0, fun q x hx => hC (g q) x hx⟩,
      fun c => sgmc_cl_comp g (hd c)⟩

theorem sgmc_data_comp (g : P' → P) {M : ℕ} {U : P → Set (ι × κ → ℝ)}
    {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}
    {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ} {l : P → (ι × κ → ℝ) → ℝ}
    (d : SgqData M U W β A l) :
    SgqData M (fun q => U (g q)) (fun q => W (g q)) (fun q => β (g q))
      (fun q => A (g q)) (fun q => l (g q)) where
  beta := fun q => d.beta (g q)
  smooth_l := fun q => d.smooth_l (g q)
  entry := fun m hm i j => sgmc_cl_comp g (d.entry m hm i j)
  symm := fun q x hx i j c => d.symm (g q) x hx i j c
  det := fun q x hx => d.det (g q) x hx
  inv := by
    obtain ⟨C, hC0, hC⟩ := d.inv
    exact ⟨C, hC0, fun q x hx i j => hC (g q) x hx i j⟩
  det_diag := fun q x hx e => d.det_diag (g q) x hx e
  inv_diag := by
    obtain ⟨C, hC0, hC⟩ := d.inv_diag
    exact ⟨C, hC0, fun q x hx e a a' => hC (g q) x hx e a a'⟩
  volume := fun m hm e a => sgmc_cl_comp g (d.volume m hm e a)
  density := fun m hm c => sgmc_cl_comp g (d.density m hm c)

theorem sgmc_factor_comp (g : P' → P) {M : ℕ} {U : P → Set (ι × κ → ℝ)}
    {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ} {Δ : ι → P → (ι × κ → ℝ) → ℝ}
    (h : SgqFactor M U W β Δ) :
    SgqFactor M (fun q => U (g q)) (fun q => W (g q)) (fun q => β (g q))
      (fun e q => Δ e (g q)) where
  cls := fun m hm e => sgmc_cl_comp g (h.cls m hm e)
  gain := fun m hm e a => sgmc_cl_comp g (h.gain m hm e a)

theorem sgmc_weight_comp (g : P' → P) {U : P → Set (ι × κ → ℝ)}
    {W : P → Finset ι → (ι × κ → ℝ) → ℝ} (w : SgqWeight U W) :
    SgqWeight (fun q => U (g q)) (fun q => W (g q)) where
  isOpen := fun q => w.isOpen (g q)
  nonneg := fun q E x => w.nonneg (g q) E x
  one := fun q e x hx => w.one (g q) e x hx
  mul := by
    obtain ⟨C, hC0, hC⟩ := w.mul
    exact ⟨C, hC0, fun q x hx E₁ E₂ hne => hC (g q) x hx E₁ E₂ hne⟩
  mono := by
    obtain ⟨C, hC0, hC⟩ := w.mono
    exact ⟨C, hC0, fun q x hx E₁ E₂ hne hsub => hC (g q) x hx E₁ E₂ hne hsub⟩

end RieszChaos.ProofsB
