module

public import RieszChaos.ProofsB.SignCore.SgeJets
public import RieszChaos.ProofsB.S6.Piola

/-! # The diagonal divergence is a logarithmic determinant derivative -/
@[expose] public section

namespace RieszChaos.ProofsB

open scoped ContDiff Topology

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sge_pd_line {g : (ι × κ → ℝ) → ℝ} {x : ι × κ → ℝ}
    (hg : DifferentiableAt ℝ g x) (c : ι × κ) :
    HasDerivAt (fun t : ℝ => g (x + t • (Pi.single c 1 : ι × κ → ℝ))) (sgqPd c g x) 0 := by
  let v : ι × κ → ℝ := Pi.single c 1
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).smul_const v |>.const_add x
  have he : HasFDerivAt g (fderiv ℝ g x) (x + (0:ℝ) • v) := by simpa using hg.hasFDerivAt
  exact he.comp_hasDerivAt (0:ℝ) hl

theorem sge_pd_logdet {A : (ι × κ → ℝ) → Matrix κ κ ℝ}
    {x : ι × κ → ℝ} (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hd : (A x).det ≠ 0) (hl : DifferentiableAt ℝ (fun y => Real.log (A y).det) x)
    (c : ι × κ) :
    sgqPd c (fun y => Real.log (A y).det) x =
    ∑ i, ∑ j, (A x)⁻¹ i j * sgqPd c (fun y => A y j i) x := by
  let B (t : ℝ) := A (x + t • (Pi.single c 1 : ι × κ → ℝ))
  let B' : Matrix κ κ ℝ := fun i j => sgqPd c (fun y => A y i j) x
  have he : B 0 = A x := by simp [B]
  have ht := S6.hasDerivAt_det_entries (M := B) (M' := B') (t₀ := 0)
    (fun i j => sge_pd_line (hA i j) c)
  have h := (sge_pd_line hl c).unique (ht.log (by rw [he]; exact hd))
  rw [he] at h
  rw [h, Matrix.inv_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, B', div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
  {b : P → ℝ} {M : ℕ} {E : Finset ι} {g h : P → (ι × κ → ℝ) → ℝ}

theorem sge_cl_congr (ho : ∀ p, IsOpen (U p))
    (hg : SgqCl U W b M E g) (he : ∀ p, ∀ x ∈ U p, h p x = g p x) :
    SgqCl U W b M E h := by
  induction M generalizing g h E with
  | zero =>
    rw [SgqCl] at hg ⊢
    obtain ⟨hs,C,hC,hb⟩ := hg
    exact ⟨fun p => (hs p).congr (he p),C,hC,
      fun p x hx => by rw [he p x hx]; exact hb p x hx⟩
  | succ M ih =>
    rw [SgqCl] at hg ⊢
    obtain ⟨⟨hs,C,hC,hb⟩,hd⟩ := hg
    refine ⟨⟨fun p => (hs p).congr (he p),C,hC,
      fun p x hx => by rw [he p x hx]; exact hb p x hx⟩,fun c => ih (hd c) ?_⟩
    intro p x hx
    have he' : h p =ᶠ[𝓝 x] g p := Filter.eventually_of_mem ((ho p).mem_nhds hx) (he p)
    simp only [sgqPd, he'.fderiv_eq]

#print axioms sge_pd_line
#print axioms sge_pd_logdet
#print axioms sge_cl_congr

end RieszChaos.ProofsB
