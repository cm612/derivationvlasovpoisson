module
public import ChaosF.Section5.Proofs.FutureInternalStep
public import ChaosF.Section5.MidDefs
public import ChaosF.Section5.Proofs.VisitWeightMain

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S3 ChaosF.S5

/-- The original weight is its constant m/N plus a uniformly bounded
nonnegative term supported on an actual hit before τ. -/
theorem future_weight_support (T pad Cf cf A : ℝ) (hA : 1≤A) (Bs : ℕ→ℝ) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N≥N₀,2≤N →
      ∀ Q : Piece,Q.Ok N Bs → ∀ t∈Icc 0 T,∀ x y : Phase,
      0≤Q.I E N A t x y ∧ Q.I E N A t x y≤Q.m N/N+
        (if FutureActualHit E t (scTau N) (A*Q.r) x y then C else 0) := by
  classical
  obtain ⟨C,hC,N₀,hW⟩ := visit_weight_parameters T pad Cf cf A hA
  refine ⟨C,hC,N₀,?_⟩
  intro E hE hET N hN h2 Q hQ t ht x y
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨hv₀,hv₀v,hv,hvτ⟩ := visit_lag_params N h2 Q.v₀ Q.v hQ.lag
  have he : Q.m N/N=scTau N*Q.r^2 := by unfold Piece.m; field_simp
  have h := ((hW E hE hET N hN h2 t ht Q.r Q.v₀ Q.v hr hQ.high hv₀ hv₀v hv hvτ).2 x).1 y
  have hb : 0≤Q.I E N A t x y ∧ Q.I E N A t x y≤C := by simpa only [Piece.I,Piece.ell,he] using h
  refine ⟨hb.1,?_⟩
  by_cases hHit : FutureActualHit E t (scTau N) (A*Q.r) x y
  · exact hb.2.trans (by rw [if_pos hHit]; exact le_add_of_nonneg_left (by unfold Piece.m scTau powScale; positivity))
  · rw [if_neg hHit,add_zero]
    have hz : (∫ u in Q.v₀..Q.v, if ‖(E.φ (t+u) t x).1-(E.φ (t+u) t y).1‖≤A*Q.r then
      Q.ell+min 1 (Q.r+‖(E.φ (t+u) t x).2-(E.φ (t+u) t y).2‖) else 0)=0 := by
      calc
        _ = ∫ _ in Q.v₀..Q.v,(0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le hv₀v] at hu
          have hNo : ¬‖(E.φ (t+u) t x).1-(E.φ (t+u) t y).1‖≤A*Q.r :=
            fun h=>hHit ⟨u,⟨hv₀.trans hu.1,hu.2.trans hvτ⟩,h⟩
          simp [hNo]
        _ = _ := by simp
    unfold Piece.I
    rw [hz,mul_zero,add_zero]
end ChaosF.Proofs
