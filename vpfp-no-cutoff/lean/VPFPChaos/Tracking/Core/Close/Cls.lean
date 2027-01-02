module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import VPFPChaos.Tracking.Core.Close.Jet

/-!
# A class of `(s,z)`-functions closed under the operations of the backward calculus

`trkCL_P t n F` says: `F : ℝ → V → ℝ` is continuous on `S = [0,t] × V`, and for `n ≥ 1` the
functions `F s` are differentiable and every directional derivative `D_h F` lies in the class
with `n - 1`.  The class is closed under congruence (on `[0,t]`), sums, products and constants,
and contains the smooth functions of `(s,z)`.

Main declarations: `trkCL_P`, `trkCL_P_congr`, `trkCL_P_mono`, `trkCL_P_const`, `trkCL_P_add`,
`trkCL_P_mul`, `trkCL_P_sum`, `trkCL_P_smooth`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open Set Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The class `P n` of `(s,z)`-functions on `[0,t] × V`. -/
def trkCL_P (t : ℝ) : ℕ → (ℝ → V → ℝ) → Prop
  | 0, F => ContinuousOn (fun p : ℝ × V => F p.1 p.2) (Icc 0 t ×ˢ univ)
  | n + 1, F => ContinuousOn (fun p : ℝ × V => F p.1 p.2) (Icc 0 t ×ˢ univ) ∧
      (∀ s ∈ Icc (0 : ℝ) t, Differentiable ℝ (F s)) ∧
      ∀ h : V, trkCL_P t n (fun s z => fderiv ℝ (F s) z h)

theorem trkCL_P_zero_def {t : ℝ} (F : ℝ → V → ℝ) :
    trkCL_P t 0 F ↔ ContinuousOn (fun p : ℝ × V => F p.1 p.2) (Icc 0 t ×ˢ univ) := Iff.rfl

theorem trkCL_P_succ_def {t : ℝ} (n : ℕ) (F : ℝ → V → ℝ) :
    trkCL_P t (n + 1) F ↔ (ContinuousOn (fun p : ℝ × V => F p.1 p.2) (Icc 0 t ×ˢ univ) ∧
      (∀ s ∈ Icc (0 : ℝ) t, Differentiable ℝ (F s)) ∧
      ∀ h : V, trkCL_P t n (fun s z => fderiv ℝ (F s) z h)) := Iff.rfl

/-- The class is invariant under changes of the functions on `[0,t] × V`. -/
theorem trkCL_P_congr {t : ℝ} (n : ℕ) {F G : ℝ → V → ℝ}
    (H : ∀ s ∈ Icc (0 : ℝ) t, ∀ z, F s z = G s z) (hF : trkCL_P t n F) : trkCL_P t n G := by
  induction n generalizing F G with
  | zero =>
    rw [trkCL_P_zero_def] at hF ⊢
    exact hF.congr (fun p hp => (H p.1 hp.1 p.2).symm)
  | succ n ih =>
    rw [trkCL_P_succ_def] at hF ⊢
    obtain ⟨c, d, e⟩ := hF
    refine ⟨c.congr (fun p hp => (H p.1 hp.1 p.2).symm), fun s hs => ?_, fun h => ?_⟩
    · have hfun : F s = G s := funext (H s hs)
      rw [← hfun]
      exact d s hs
    · refine ih (fun s hs z => ?_) (e h)
      have hfun : F s = G s := funext (H s hs)
      simp only [hfun]

/-- Dropping one layer of derivatives. -/
theorem trkCL_P_mono {t : ℝ} (n : ℕ) {F : ℝ → V → ℝ} (hF : trkCL_P t (n + 1) F) :
    trkCL_P t n F := by
  induction n generalizing F with
  | zero =>
    rw [trkCL_P_succ_def] at hF
    rw [trkCL_P_zero_def]
    exact hF.1
  | succ n ih =>
    rw [trkCL_P_succ_def] at hF ⊢
    exact ⟨hF.1, hF.2.1, fun h => ih (hF.2.2 h)⟩

/-- Constants lie in every class. -/
theorem trkCL_P_const {t : ℝ} (n : ℕ) (c : ℝ) : trkCL_P (V := V) t n (fun _ _ => c) := by
  induction n generalizing c with
  | zero => rw [trkCL_P_zero_def]; exact continuousOn_const
  | succ n ih =>
    rw [trkCL_P_succ_def]
    refine ⟨continuousOn_const, fun _ _ => differentiable_const c, fun h => ?_⟩
    refine trkCL_P_congr n (F := fun _ _ => (0 : ℝ)) (fun s _ z => ?_) (ih 0)
    simp

/-- Sums of two members. -/
theorem trkCL_P_add {t : ℝ} (n : ℕ) {F G : ℝ → V → ℝ} (hF : trkCL_P t n F)
    (hG : trkCL_P t n G) : trkCL_P t n (fun s z => F s z + G s z) := by
  induction n generalizing F G with
  | zero =>
    rw [trkCL_P_zero_def] at hF hG ⊢
    exact hF.add hG
  | succ n ih =>
    rw [trkCL_P_succ_def] at hF hG ⊢
    refine ⟨hF.1.add hG.1, fun s hs => (hF.2.1 s hs).add (hG.2.1 s hs), fun h => ?_⟩
    refine trkCL_P_congr n (F := fun s z => fderiv ℝ (F s) z h + fderiv ℝ (G s) z h)
      (fun s hs z => ?_) (ih (hF.2.2 h) (hG.2.2 h))
    show fderiv ℝ (F s) z h + fderiv ℝ (G s) z h =
      fderiv ℝ (fun z' => F s z' + G s z') z h
    rw [show (fun z' => F s z' + G s z') = F s + G s from rfl,
      fderiv_add (hF.2.1 s hs z) (hG.2.1 s hs z)]
    rfl

/-- Products of two members (Leibniz rule for the directional derivatives). -/
theorem trkCL_P_mul {t : ℝ} (n : ℕ) {F G : ℝ → V → ℝ} (hF : trkCL_P t n F)
    (hG : trkCL_P t n G) : trkCL_P t n (fun s z => F s z * G s z) := by
  induction n generalizing F G with
  | zero =>
    rw [trkCL_P_zero_def] at hF hG ⊢
    exact hF.mul hG
  | succ n ih =>
    rw [trkCL_P_succ_def] at hF hG ⊢
    have hF' := trkCL_P_mono n (trkCL_P_succ_def n F |>.mpr hF)
    have hG' := trkCL_P_mono n (trkCL_P_succ_def n G |>.mpr hG)
    refine ⟨hF.1.mul hG.1, fun s hs => (hF.2.1 s hs).mul (hG.2.1 s hs), fun h => ?_⟩
    refine trkCL_P_congr n (F := fun s z => F s z * fderiv ℝ (G s) z h +
        G s z * fderiv ℝ (F s) z h) (fun s hs z => ?_)
      (trkCL_P_add n (ih hF' (hG.2.2 h)) (ih hG' (hF.2.2 h)))
    show F s z * fderiv ℝ (G s) z h + G s z * fderiv ℝ (F s) z h =
      fderiv ℝ (fun z' => F s z' * G s z') z h
    rw [show (fun z' => F s z' * G s z') = F s * G s from rfl,
      fderiv_mul (hF.2.1 s hs z) (hG.2.1 s hs z)]
    simp [smul_eq_mul]

/-- Finite sums of members. -/
theorem trkCL_P_sum {t : ℝ} {ι : Type*} (s : Finset ι) (n : ℕ) (F : ι → ℝ → V → ℝ)
    (hF : ∀ i, trkCL_P t n (F i)) : trkCL_P t n (fun r z => ∑ i ∈ s, F i r z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact trkCL_P_congr n (F := fun _ _ => (0 : ℝ)) (fun r _ z => by simp)
      (trkCL_P_const n 0)
  | insert a s ha ih =>
    refine trkCL_P_congr n (F := fun r z => F a r z + ∑ i ∈ s, F i r z)
      (fun r _ z => by simp only [Finset.sum_insert ha]) (trkCL_P_add n (hF a) ih)

/-- Smooth functions of `(s,z)` lie in every class. -/
theorem trkCL_P_smooth {t : ℝ} (n : ℕ) {Q : ℝ × V → ℝ} (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) :
    trkCL_P (V := V) t n (fun s z => Q (s, z)) := by
  induction n generalizing Q with
  | zero =>
    rw [trkCL_P_zero_def]
    exact hQ.continuous.continuousOn
  | succ n ih =>
    rw [trkCL_P_succ_def]
    have hdiff : ∀ s : ℝ, Differentiable ℝ (fun z : V => Q (s, z)) := fun s =>
      (hQ.differentiable (by simp)).comp ((differentiable_const s).prodMk differentiable_id)
    refine ⟨hQ.continuous.continuousOn, fun s _ => hdiff s, fun h => ?_⟩
    have hQ' : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V => fderiv ℝ Q p (0, h)) :=
      (hQ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    refine trkCL_P_congr n (F := fun s z => fderiv ℝ Q (s, z) (0, h)) (fun s _ z => ?_)
      (ih hQ')
    have hc : HasFDerivAt (fun z' : V => ((s, z') : ℝ × V)) (ContinuousLinearMap.inr ℝ ℝ V) z :=
      hasFDerivAt_prodMk_right s z
    have hd := ((hQ.differentiable (by simp)) (s, z)).hasFDerivAt.comp z hc
    show fderiv ℝ Q (s, z) (0, h) = fderiv ℝ (fun z' => Q (s, z')) z h
    rw [show (fun z' => Q (s, z')) = Q ∘ (fun z' => ((s, z') : ℝ × V)) from rfl, hd.fderiv]
    rfl

/-- Jets of the backward test: `(s,z) ↦ ∂^j U_s(z)[m]` lies in every class. -/
theorem trkCL_P_iteratedFDeriv {t : ℝ} {U : ℝ → V → ℝ}
    (hS : ∀ s ∈ Icc (0 : ℝ) t, ∀ k : ℕ, ContDiff ℝ k (U s))
    (hC : ∀ j : ℕ, ContinuousOn (fun p : ℝ × V => iteratedFDeriv ℝ j (U p.1) p.2)
      (Icc 0 t ×ˢ univ)) :
    ∀ (n j : ℕ) (m : Fin j → V), trkCL_P (V := V) t n (fun s z => iteratedFDeriv ℝ j (U s) z m) := by
  intro n
  induction n with
  | zero =>
    intro j m
    rw [trkCL_P_zero_def]
    exact (continuous_eval_const m).comp_continuousOn (hC j)
  | succ n ih =>
    intro j m
    rw [trkCL_P_succ_def]
    refine ⟨(continuous_eval_const m).comp_continuousOn (hC j), fun s hs => ?_, fun h => ?_⟩
    · have hd : Differentiable ℝ (iteratedFDeriv ℝ j (U s)) :=
        (hS s hs (j + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => V) ℝ m).differentiable).comp hd
    · refine trkCL_P_congr n (fun s hs z => ?_) (ih (j + 1) (Fin.cons h m))
      exact (trkCL_fderiv_iteratedFDeriv_apply j (hS s hs (j + 1)) m z h).symm

/-- A derivative in a direction `A s z` depending on `(s,z)` lies in the class, provided its
coordinates and the directional derivatives along a basis do. -/
theorem trkCL_P_fderiv_apply {t : ℝ} [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) {U : ℝ → V → ℝ} {A : ℝ → V → V} (n : ℕ)
    (hU : ∀ i, trkCL_P (V := V) t n (fun s z => fderiv ℝ (U s) z (b i)))
    (hA : ∀ i, trkCL_P (V := V) t n (fun s z => b.coord i (A s z))) :
    trkCL_P (V := V) t n (fun s z => fderiv ℝ (U s) z (A s z)) := by
  have key : ∀ s z, fderiv ℝ (U s) z (A s z) =
      ∑ i, b.coord i (A s z) * fderiv ℝ (U s) z (b i) := by
    intro s z
    conv_lhs => rw [← b.sum_repr (A s z)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  refine trkCL_P_congr n (F := fun s z => ∑ i ∈ Finset.univ,
      (fun r z' => b.coord i (A r z') * fderiv ℝ (U r) z' (b i)) s z)
    (fun s _ z => (key s z).symm) ?_
  exact trkCL_P_sum Finset.univ n _ (fun i => trkCL_P_mul n (hA i) (hU i))

end VPFPChaos.Tracking.Core
