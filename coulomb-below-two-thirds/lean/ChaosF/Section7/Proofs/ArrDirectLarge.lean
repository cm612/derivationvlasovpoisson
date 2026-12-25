module

public import ChaosF.Section7.Proofs.ArrDirectProb
public import ChaosF.Section7.Proofs.ArrDirectFar

/-! # Boundary pairs outside the coarse radius -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

theorem arr_direct_large (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 0 < κ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n₀ ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
      ∀ (X : (Fin (n+2) → Phase) → ℝ) (M : ℝ),
      arr_DFactor N (RepulsiveChaos.markLaw F.E.f (L.I.from' b)) X M →
      ∀ p, arr_DValid N F p → scRf N ≤ p.2.1 →
      arr_DProb F L b κ X p M C := by
  obtain ⟨C,hC,n₁,hprobe⟩ := arr_probe_disjoint P hP Bs T pad Cf cf κ hκ n
  obtain ⟨A,hA,n₂,hfar⟩ := arr_direct_far P hP Bs T pad Cf cf κ hκ
  refine ⟨C*A,by positivity,n₁+n₂,?_⟩
  intro F N L b hn h ho X M hx p hp hy
  obtain ⟨V,hv,hm,hnear⟩ := hfar F N L b (by omega) h ho _ _ _ hy hp.2.1 hp.1
  obtain ⟨_,hL⟩ := ho
  obtain ⟨hz₀,hu₀,hy₀,ht⟩ := arr_dvalid_pos h.two hp
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn' _
  have ha : L.I.a ∈ Icc F.α F.θ :=
    ⟨hL.start,hL.order.trans (hL.suffix.trans hL.stop)⟩
  let Q (w : Fin (n+2) → Phase) := (∀ ξ : Pos, ‖ξ‖ ≤ 3 →
    ![w 0,((w 1).1+scRf N • ξ,(w 1).2)] ∈ V) ∧ p.2.2 ≤ X w
  let Q' (w : Fin (n+2) → Phase) := ![w 0,w 1] ∈ V ∧ p.2.2 ≤ X w
  have hmeas : Measurable (fun w : Fin (n+2) → Phase => ![w 0,w 1]) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_pi_apply _
    · exact measurable_pi_apply _
  have hq : MeasurableSet {w | Q' w} := (hv.preimage hmeas).inter (hx.2 _ ht).1
  have hshift (w) (ξ : Pos) (hξ : ‖ξ‖ ≤ 3) (hw : Q w) :
      Q' (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2)) := by
    refine ⟨?_,(hx.2 _ ht).2.1 w ξ hw.2⟩
    rw [Function.update_of_ne (zero_ne_one : (0:Fin (n+2)) ≠ 1),Function.update_self]
    exact hw.1 ξ hξ
  let m := M/p.2.2*(A*(N:ℝ)^2*p.2.1*scRf N^2*p.1.2^3)
  have hM := hx.1
  have hm₀ : 0 ≤ m := by unfold m; positivity
  have he : C*(p.1.1/scRf N)^2*m = C*A*arr_DMass N p M := by
    unfold arr_DMass m
    field_simp
    <;> ring
  intro k
  rw [← he]
  refine (measure_mono ?_).trans (hprobe F N L b (by omega) h ha hL.order hL.suffix hL.stop
    Q Q' hq hshift m hm₀ ?_ _ hp.1 k)
  · rintro Z ⟨f,hf,hfine⟩
    refine ⟨f,hf,?_⟩
    intro i
    obtain ⟨hf',hspeed,hpr,hx'⟩ := hfine i
    exact ⟨hf',hnear Z _ _ hspeed hpr hf',hx'⟩
  · refine le_trans ?_ (arr_factor_bound hx ht hv hm)
    exact mul_le_mul_of_nonneg_left (measure_mono fun _ hw => hw.1) bot_le

end ChaosF.Proofs
