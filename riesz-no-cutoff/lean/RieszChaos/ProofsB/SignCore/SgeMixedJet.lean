module

public import RieszChaos.ProofsB.SignCore.SgeMixed
public import RieszChaos.ProofsB.SignCore.SgeStepPartial
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Interpolation of the coordinate jets on an open set -/
@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric
open scoped ContDiff

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sge_pd_fold_smooth {U : Set (ι × κ → ℝ)} (hU : IsOpen U)
    {f : (ι × κ → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (l : List (ι × κ)) :
    ContDiffOn ℝ ∞ (l.foldr sgqPd f) U := by
  induction l with
  | nil => exact hf
  | cons d l ih =>
    let L : ((ι × κ → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply (𝕜 := ℝ) (E' := ι × κ → ℝ) (Fₗ' := ℝ) (Pi.single d 1)
    exact L.contDiff.comp_contDiffOn ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp ih).2

theorem sge_mixed_jet (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : ℕ) (hM : 1 ≤ M) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (δ A : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ A →
      ∀ (U : Set (ι × κ → ℝ)), IsOpen U → ∀ f : (ι × κ → ℝ) → ℝ,
      ContDiffOn ℝ ∞ f U → ∀ x, closedBall x ((k:ℝ) * (3^M * δ)) ⊆ U →
      (∀ z ∈ U, |f z| ≤ A) →
      (∀ n, M ≤ n → n ≤ M+k → ∀ z ∈ U, ∀ a : Fin n → ι × κ,
        δ^M * |iteratedFDeriv ℝ n f z (fun i => Pi.single (a i) 1)| ≤ A) →
      ∀ a : Fin k → ι × κ,
        δ^k * |iteratedFDeriv ℝ k f x (fun i => Pi.single (a i) 1)| ≤ C * A := by
  obtain ⟨C,hC,h⟩ := sge_mixed_bound (X := ι × κ → ℝ) (I := ι × κ) M hM k
  refine ⟨C,hC,?_⟩
  intro δ A hδ hu hA U hU f hf x hx hb ht a
  have hh := h δ A hδ hu hA (fun c => Pi.single c 1) (fun c => by simp [Pi.norm_single])
    (fun ds => ds.foldr sgqPd f) x
  have hd : ∀ ds : List (ι × κ), ∀ z ∈ U, DifferentiableAt ℝ (ds.foldr sgqPd f) z :=
    fun ds z hz => ((sge_pd_fold_smooth hU hf ds).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)
  have hz : x ∈ U := hx (mem_closedBall_self (by positivity))
  have H := hh (fun ds _ z hzz => ⟨hd ds z (hx hzz), fun _ => rfl⟩)
    (fun z hzz => hb z (hx hzz)) (fun l hl hk z hzz => by
      rw [sge_fold_sgqPd hU hf l (hx hzz)]
      exact ht l.length hl hk z (hx hzz) l.get)
    (List.ofFn a) (by simp)
  rw [sge_fold_sgqPd hU hf _ hz] at H
  have he : ∀ (m : ℕ) (hm : m = k),
      iteratedFDeriv ℝ m f x (fun i => Pi.single (a (Fin.cast hm i)) 1) =
        iteratedFDeriv ℝ k f x (fun i => Pi.single (a i) 1) := by
    intro m hm
    subst m
    rfl
  simpa only [List.get_ofFn, he _ List.length_ofFn] using H

#print axioms sge_pd_fold_smooth
#print axioms sge_mixed_jet
end RieszChaos.ProofsB
