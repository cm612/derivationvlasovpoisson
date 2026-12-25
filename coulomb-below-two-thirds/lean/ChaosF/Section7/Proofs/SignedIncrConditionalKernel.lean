module

public import ChaosF.Section7.Proofs.SignedIncrKernelMeasurable

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- Jointly measurable kernel for a specific frozen matching pair;
the time integral is exactly the frozen increment before any
replacement of density, gate, marker or force argument. -/
theorem signed_incr_conditional_kernel {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok) {Λ : ℝ} (hL : L.Ok F Λ)
    (hρ : F.E.ε N ≤ scRho N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (C : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) :
    ∃ G : (Pos × Pos) × ℝ → ℝ, Measurable G ∧
      (∀ xy t, t ∈ Icc L.I.b L.T' →
        let Z := shift Zh (freeze M C e (glue M ξ (Function.update ω e xy)))
        let i := (M e).1
        let j := (M e).2
        let Y := ypos F L false Z i j t
        let Q := Qhat F L χ Zh Z i j t
        let D := fineK F.E F.Kt N
        G (xy,t) = (charge N*(F.mult L.I.a Z i j*F.mark L.I.a Z L.Em i j)) *
          inner ℝ (D (Y+Q)-D Y) (F.coef L.I.a Z i j t)) ∧
      ∀ xy, Xinc F L χ Zh M ξ C (Function.update ω e xy) e =
        ∫ t in Icc L.I.b L.T', G (xy,t) := by
  obtain ⟨G,hG,he,hwork⟩ := signed_incr_kernel_measurable L χ Zh P Bs T pad Cf cf h hP hL
    (M e).1 (M e).2 hρ
  let Z := fun xy => shift Zh (freeze M C e (glue M ξ (Function.update ω e xy)))
  have hw : Measurable (fun xy : Pos × Pos => Function.update ω e xy) := by
    apply measurable_pi_iff.mpr
    intro k
    by_cases hk : k=e
    · subst k
      simp only [Function.update_self]
      exact measurable_id
    · simp only [Function.update_of_ne hk]
      exact measurable_const
  have hZ : Measurable Z := (xv_glue_freeze_shift_meas Zh ξ M C e).comp hw
  refine ⟨fun p => G (Z p.1,p.2),hG.comp ((hZ.comp measurable_fst).prodMk measurable_snd),?_,?_⟩
  · intro xy t ht
    exact he (Z xy) t ht
  · intro xy
    exact hwork (Z xy)

end ChaosF.S7
