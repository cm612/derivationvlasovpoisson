module
public import ChaosF.Section7.Proofs.SignedIncrAffineMultJets
public import ChaosF.Section7.Proofs.SignedIncrAffineMarkerProduct
public import ChaosF.Section7.Proofs.SignedIncrOuterMarker
public import ChaosF.Section7.Proofs.SignedIncrOffsets

@[expose] public section
namespace ChaosF.S7
open Set Metric S6 ChaosF.Proofs
open scoped NNReal

/-- The probe update in the reference proxy is the same array
as the actual clipped update on the unit ball. -/
theorem signed_incr_probe_offsets_exact {N n : ℕ} (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
    (A : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) (x y : Pos) (hx : ‖x‖ ≤ 1) :
    shift Zh (Function.update (freeze M A e (glue M ξ (Function.update ω e (0,y)))) (M e).1 x) =
      shift Zh (freeze M A e (glue M ξ (Function.update ω e (x,y)))) := by
  rw [←signed_incr_raw_left_eq Zh M hM ξ A ω e x y hx]
  funext k
  by_cases h : k=(M e).1
  · subst k
    simp [shift,signedIncrRawLeft]
  · simp [shift,signedIncrRawLeft,Function.update_of_ne h]

/-- Jointly replace the true multiplier and marker on the conditional
probe. The row errors are time and velocity errors and the marker
only pays its short launch window. -/
theorem signed_incr_weight_proxy (P : Prof) (hP : P.Ok) :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
    ∀ {F : Pred} {N n : ℕ} (L : Restart N) (Zh : Config N)
      (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
      (A : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) (y : Pos)
      (ζ : Fin N → Pos) (hζ : ∀ k,‖ζ k‖ ≤ 1) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
      (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ₀ : ℝ} (hL : L.Ok F Λ₀) (ho : L.Outer)
      (a Λ : ℝ) (ha : 8 ≤ a) (hΛ : 0 ≤ Λ) (S : Finset (Fin N))
      (hS : F.Coarse L.I.a Zh a Λ S) (hi : (M e).1 ∈ S) (hj : (M e).2 ∈ S)
      (hgate : 0<F.mult L.I.a (shift Zh ζ) (M e).1 (M e).2)
      (Lφ Lχ Lm : ℝ≥0) (hφ : LipschitzWith Lφ F.P.φ)
      (hχ : LipschitzWith Lχ F.P.χ) (hm : LipschitzWith Lm F.P.ωm)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hR : 0<scRf N) (hτ : 0<scTau N)
      (hf : 4*scRf N ≤ 2*scYf N) (hv : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N),
      let s := L.I.a
      let i := (M e).1
      let j := (M e).2
      let η := freeze M A e (glue M ξ (Function.update ω e (0,y)))
      let u := fun x => signedIncrAffineMult (F:=F) s Zh (Function.update η i x) i j
      let v := fun x => signedIncrAffineMark (F:=F) s Zh (Function.update η i x) L.Em i j
      let Z := fun x => shift Zh (freeze M A e (glue M ξ (Function.update ω e (x,y))))
      let δ := (250000*(Lχ:ℝ)*(1400*(Lφ:ℝ)*(scYv N/scUv N)+C₃*(4*Cf*scTau N^2)))*Λ+
        4*Λ*((Lm:ℝ)*(4*Cf*(4*hMark N)^2))
      ContDiffOn ℝ 2 u (ball (0:Pos) 3) ∧ ContDiffOn ℝ 2 v (ball (0:Pos) 3) ∧
      (∀ x,u x ∈ Icc (0:ℝ) 1 ∧ v x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ ball (0:Pos) 3,∀ k ≤ (2:ℕ),‖iteratedFDeriv ℝ k u x‖ ≤ C₁*(1+Λ^2)) ∧
      (∀ x ∈ ball (0:Pos) 3,∀ k ≤ (2:ℕ),‖iteratedFDeriv ℝ k v x‖ ≤ C₂*(1+Λ^2)^2) ∧
      (∀ x,‖x‖ ≤ 1 → |F.mult s (Z x) i j*F.mark s (Z x) L.Em i j-u x*v x| ≤ δ) := by
  obtain ⟨C₁,hC₁,hJm⟩ := signed_incr_affine_mult_jets P hP
  obtain ⟨C₂,hC₂,hJM⟩ := signed_incr_affine_mark_jets P hP
  obtain ⟨C₃,hC₃,hE⟩ := signed_incr_affine_mult_error P hP
  refine ⟨C₁,C₂,C₃,hC₁,hC₂,hC₃,?_⟩
  intro F N n L Zh M hM ξ A ω e y ζ hζ Bs T pad Cf cf h Λ₀ hL ho a Λ ha hΛ S hS hi hj hgate
    Lφ Lχ Lm hφ hχ hm hexp hR hτ hf hv hu
  dsimp only
  let s := L.I.a
  let i := (M e).1
  let j := (M e).2
  let η := freeze M A e (glue M ξ (Function.update ω e (0,y)))
  have hpF : F.P.Ok := h.prof.symm ▸ hP
  have hη := signed_incr_frozen_unit M ξ A (Function.update ω e (0,y)) e
  have hEm : ∀ t,L.Em t ∈ Icc (0:ℝ) 1 := hL.em_mem
  have hN : 1 ≤ N := by have := h.two; omega
  have hwin := signed_incr_outer_marker_window L hL ho hN
  obtain ⟨hmC,hmI,hmJ⟩ := hJm s Zh η ζ hη hζ Bs T pad Cf cf h hexp hR hτ hf hv hu a Λ hΛ S hS i i j hi hj hgate
  obtain ⟨hMC,hMI,hMJ⟩ := hJM s Zh η hη Bs T pad Cf cf h (scRf N) a Λ rfl hR ha hΛ S hS L.Em hEm i i j hi hj
  refine ⟨hmC,hMC,fun x => ⟨hmI x,hMI x⟩,hmJ,hMJ,?_⟩
  intro x hx
  let η' := Function.update η i x
  let Z := shift Zh η'
  let u := signedIncrAffineMult (F:=F) s Zh η' i j
  let v := signedIncrAffineMark (F:=F) s Zh η' L.Em i j
  let f := F.mult s Z i j
  let g := F.mark s Z L.Em i j
  have hη' (k : Fin N) : ‖η' k‖ ≤ 1 := by
    by_cases hk : k=i
    · subst k
      simpa [η'] using hx
    · simpa [η',Function.update_of_ne hk] using hη k
  have hZ := signed_incr_probe_offsets_exact Zh M hM ξ A ω e x y hx
  rw [←hZ]
  change |f*g-u*v| ≤ _
  have hmerr := hE s Zh η' ζ hη' hζ Bs T pad Cf cf h Lφ Lχ hφ hχ hexp hR hτ hf hv hu
    a Λ S hS i j hi hj hgate
  have hMerr := signed_incr_marker_product_error s Zh η' hη' P Bs T pad Cf cf h hpF hR hexp L.Em hEm
    (4*hMark N) (by unfold hMark sch1 powScale; positivity) (fun t _ ht => hwin t ht)
    Lm hm a Λ ha S hS i j hi hj
  have hg : g ∈ Icc (0:ℝ) 1 := by
    have hfac (l k : Fin N) : F.mw s Z L.Em l k ∈ Icc (0:ℝ) 1 :=
      pi_markerW_bounds L.Em hEm F.P.ωm hpF.ωm.2.1 F.P.ψm hpF.ψm.nonneg hpF.ψm.one _ _ _ _
    have ht (k : Fin N) : (1-F.mw s Z L.Em i k)*(1-F.mw s Z L.Em j k) ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (sub_nonneg.mpr (hfac i k).2) (sub_nonneg.mpr (hfac j k).2),
        mul_le_one₀ (sub_le_self _ (hfac i k).1) (sub_nonneg.mpr (hfac j k).2)
          (sub_le_self _ (hfac j k).1)⟩
    exact ⟨Finset.prod_nonneg (fun k _ => (ht k).1),
      Finset.prod_le_one₀ (fun k _ => (ht k).1) (fun k _ => (ht k).2)⟩
  have hum : u ∈ Icc (0:ℝ) 1 := hmI x
  rw [show f*g-u*v=(f-u)*g+u*(g-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hg.1,abs_of_nonneg hum.1]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hg.2).trans hmerr)
    ((mul_le_of_le_one_left (abs_nonneg _) hum.2).trans hMerr)

end ChaosF.S7
