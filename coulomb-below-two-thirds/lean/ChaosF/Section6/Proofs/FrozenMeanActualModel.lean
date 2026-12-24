module
public import ChaosF.Section6.Proofs.FrozenMeanModel
public import ChaosF.Section6.Proofs.GuardKernel

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs

/-- Reference position as a smooth function of the normalized left offset. -/
noncomputable def frozenLeftPath (F : Pred) {N : ℕ} (s : ℝ) (z : Phase)
    (u : ℝ) (x : Pos) : Pos :=
  (F.E.φ u s (z.1-scRf N • x,z.2)).1

theorem frozen_actual_model (F : Pred) {N n : ℕ} (s t : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (x : Pos) :
    let i := (M e).1
    let j := (M e).2
    let Z := frozenRawArray Zh M ξ Q ω e x
    let Z₀ := shift Zh (freeze M Q e (glue M ξ (Function.update ω e (0,0))))
    let X := frozenLeftPath F (N:=N) s (Zh i)
    let E := fun u x => ChaosF.E F.E.f u (X u x)
    let Y := fun k u => (F.path s Z₀ k u).1
    (F.path s Z i t+F.corr s Z i j t).1 =
      frozenPositionModel ((Finset.univ.erase i).erase j) (charge N) s t F.KR X E Y x :=
  frozen_raw_position_formula s Zh M ξ Q ω e x t

/-- The reference and affine launch paths stay in an (O(R)) ball
uniformly in the unbounded coarse velocity. -/
theorem frozen_left_path_lip {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hR : 0<scRf N) (z : Phase) (u : ℝ) (hu : u∈Icc F.α F.θ) :
    (∀ x y, ‖frozenLeftPath F (N:=N) s z u x-frozenLeftPath F (N:=N) s z u y‖≤
      2*scRf N*‖x-y‖) ∧
    (∀ x, ‖fderiv ℝ (frozenLeftPath F (N:=N) s z u) x‖≤2*scRf N) := by
  have htime : |u-s| ≤ scTau N := abs_le.mpr
    ⟨by linarith [hu.1,h.mem.2,h.ok.length],by linarith [hu.2,h.mem.1,h.ok.length]⟩
  have hsT : s∈Icc 0 T := ⟨h.ok.start.trans h.mem.1,by rw [←h.time]; exact h.mem.2.trans h.ok.stop⟩
  have huT : u∈Icc 0 T := ⟨h.ok.start.trans hu.1,by rw [←h.time]; exact hu.2.trans h.ok.stop⟩
  have he := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime
    (by positivity : 0 ≤ max 1 Cf))).trans hexp
  let Z : Pos → Phase := fun x => (z.1-scRf N • x,z.2)
  have hZ (x y : Pos) : ‖Z x-Z y‖=scRf N*‖x-y‖ := by
    rw [Prod.norm_def]
    change max ‖(z.1-scRf N • x)-(z.1-scRf N • y)‖ ‖z.2-z.2‖ = _
    rw [show (z.1-scRf N • x)-(z.1-scRf N • y) = -(scRf N • (x-y)) by rw [smul_sub]; abel,
      sub_self,norm_zero,max_eq_left (norm_nonneg _),norm_neg,norm_smul,Real.norm_of_nonneg hR.le]
  have hl (x y : Pos) : ‖frozenLeftPath F (N:=N) s z u x-frozenLeftPath F (N:=N) s z u y‖≤
      2*scRf N*‖x-y‖ := by
    have hxy := (nc_phase_propagation T pad Cf cf F.E h.env h.time s u hsT huT (Z x) (Z y))
    rw [hZ] at hxy
    exact (norm_fst_le (F.E.φ u s (Z x) - F.E.φ u s (Z y))).trans
      (hxy.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)))
  exact ⟨hl,fun x => norm_fderiv_le_of_lip' ℝ (by positivity)
    (Filter.Eventually.of_forall fun y => hl y x)⟩

end ChaosF.S6
