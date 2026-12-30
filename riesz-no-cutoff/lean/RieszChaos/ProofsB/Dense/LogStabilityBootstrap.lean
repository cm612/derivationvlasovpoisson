module

public import RieszChaos.Information.FixedDefs
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform small-time stability in the logarithmic density metric -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- A signed log difference with bounded transport derivative K times its
space-time supremum is stable on K*T ≤ 1/2. A finite a priori bound
suffices, without continuity/measurability of a time-dependent supremum. -/
theorem dense_log_transport_bootstrap (g : ℝ→Phase→ℝ) (Φ : ℝ→Phase→Phase)
    (T K A : ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K) (hKshort : K*T ≤ 1/2)
    (honto : ∀ t∈Icc (0:ℝ) T, Function.Surjective (Φ t))
    (hinitial : ∀ z, |g 0 z| ≤ A)
    (hfinite : ∃ M : ℝ, ∀ t∈Icc (0:ℝ) T, ∀ z, |g t z| ≤ M)
    (B : ℝ→Phase→ℝ)
    (hDer : ∀ z, ∀ s∈Icc (0:ℝ) T,
      HasDerivWithinAt (fun t=>g t (Φ t z)) (B s z) (Icc 0 T) s)
    (hB : ∀ s∈Icc (0:ℝ) T, ∀ z, ∀ M ≥ 0,
      (∀ t∈Icc (0:ℝ) T, ∀ y, |g t y| ≤ M) → |B s z| ≤ K*M) :
    ∀ t∈Icc (0:ℝ) T, ∀ z, |g t z| ≤ 2*A := by
  let S := range (fun p : Icc (0:ℝ) T × Phase => |g p.1.1 p.2|)
  let M := sSup S
  obtain ⟨B₀,hB₀⟩ := hfinite
  have hb : BddAbove S := ⟨B₀,by rintro _ ⟨⟨t,z⟩,rfl⟩; exact hB₀ t t.2 z⟩
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hs : S.Nonempty := ⟨_,mem_range_self (⟨0,h0⟩,(0:Phase))⟩
  have hM (t : ℝ) (ht : t∈Icc 0 T) (z : Phase) : |g t z| ≤ M :=
    le_csSup hb (mem_range_self ((⟨t,ht⟩ : Icc (0:ℝ) T),z))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 h0 0)
  have hbound (t : ℝ) (ht : t∈Icc 0 T) (z : Phase) : |g t z| ≤ A+(K*T)*M := by
    obtain ⟨z₀,hz₀⟩ := honto t ht z
    have H := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hDer z₀) (fun s hs=>by rw [Real.norm_eq_abs]; exact hB s hs z₀ M hM0 hM) h0 ht
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1,hz₀] at H
    have he : (K*M)*t ≤ (K*T)*M := by
      calc
        _  ≤  (K*M)*T := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hK hM0)
        _ = _ := by ring
    calc
      |g t z| ≤ |g t z-g 0 (Φ 0 z₀)|+|g 0 (Φ 0 z₀)| :=
        sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
      _ ≤ (K*T)*M+A := add_le_add (H.trans he) (hinitial (Φ 0 z₀))
      _ = _ := add_comm _ _
  have hSup : M ≤ A+(K*T)*M := by
    apply csSup_le hs
    rintro _ ⟨⟨t,z⟩,rfl⟩
    exact hbound t t.2 z
  have hhalf := mul_le_mul_of_nonneg_right hKshort hM0
  intro t ht z
  exact (hM t ht z).trans (by linarith)

end RieszChaos.ProofsB
