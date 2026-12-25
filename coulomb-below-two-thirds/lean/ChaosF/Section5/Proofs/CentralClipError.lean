module
public import ChaosF.Section5.Proofs.CentralClipRow

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- All three normalized row estimates, with a nonnegative error
in the total displacement. The factor in the degree is polynomial. -/
theorem central_clip_at_error {ι V : Type} [NormedAddCommGroup V]
    (θ : V→ℝ) (φ : V→V) (C : ℝ) (h : CentralClipData θ φ C)
    (J : Finset ι) (a : ι→V) (b e : V) (L R : ℝ) (hL : 1≤L) (hR : 0≤R) (hcard : (J.card:ℝ)≤L)
    (herr : ‖e-(b+∑ i∈J,a i)‖≤R) :
    let u := ‖b‖
    let g := centralCapNorm b
    let z := fun i=>centralCapNorm (a i)
    let d := fun i=>(z i)^2
    let D := ∑ i∈J,d i
    let B := ∑ i∈J,d i*(∑ k∈J.erase i,z k)
    let ρ := min 1 R
    (|θ e-∑ i∈J,θ (a i)|+‖φ e-(b+∑ i∈J,φ (a i))‖≤514*C*L^2*(ρ+centralF1 u+g*D+B)) ∧
    θ e≤1030*C*L^3*(D+centralF1 u+ρ) ∧
    ‖φ e‖≤2*(∑ i∈J,z i+g+ρ) := by
  intro u g z d D B ρ
  let s := b+∑ i∈J,a i
  have hC : 0≤C := zero_le_one.trans h.Cpos
  have hL0 : 0≤L := zero_le_one.trans hL
  have hL2 : 1≤L^2 := one_le_pow₀ hL
  have hρ : 0≤ρ := le_min zero_le_one hR
  have hu : 0≤u := norm_nonneg _
  have hf : 0≤centralF1 u := central_F1_nonneg hu
  have hg : 0≤g := central_cap_nonneg _
  have hg1 : g≤1 := central_cap_le_one _
  have hz (i : ι) : 0≤z i := central_cap_nonneg _
  have hz1 (i : ι) : z i≤1 := central_cap_le_one _
  have hd (i : ι) : 0≤d i := sq_nonneg _
  have hD : 0≤D := sum_nonneg fun i _=>hd i
  have hB : 0≤B := sum_nonneg fun i _=>mul_nonneg (hd i) (sum_nonneg fun j _=>hz j)
  have he : centralCapNorm (e-s)≤ρ := min_le_min le_rfl herr
  have hrow := central_clip_at_sum θ φ C h J a b L hL hcard
  have hθ := (h.θlip e s).trans (mul_le_mul_of_nonneg_left he hC)
  have hφ := (h.φlip e s).trans (mul_le_mul_of_nonneg_left he hC)
  have h₁ : |θ e-∑ i∈J,θ (a i)|+‖φ e-(b+∑ i∈J,φ (a i))‖≤
      514*C*L^2*(ρ+centralF1 u+g*D+B) := by
    have htriθ := abs_sub_le (θ e) (θ s) (∑ i∈J,θ (a i))
    have htriφ := norm_sub_le_norm_sub_add_norm_sub (φ e) (φ s) (b+∑ i∈J,φ (a i))
    have hCL := mul_le_mul_of_nonneg_left hL2 (show 0≤2*C*ρ by positivity)
    nlinarith only [htriθ,htriφ,hθ,hφ,hrow,hCL,
      show 0≤2*C*L^2*(centralF1 u+g*D+B) by positivity,
      show 0≤512*C*L^2*ρ by positivity]
  refine ⟨h₁,?_,?_⟩
  · have hθsum : ∑ i∈J,θ (a i)≤D := sum_le_sum fun i _=>central_clip_theta_bound h (a i)
    have hB' : B≤L*D := by
      unfold B D
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have hh : (∑ k∈J.erase i,z k)≤L := by
        calc
          _ ≤ ∑ _k∈J.erase i,(1:ℝ) := sum_le_sum fun k _=>hz1 k
          _ = ((J.erase i).card:ℝ) := by simp
          _ ≤ J.card := by exact_mod_cast card_le_card (erase_subset i J)
          _ ≤ _ := hcard
      exact (mul_le_mul_of_nonneg_left hh (hd i)).trans_eq (by ring)
    have hθdiff : θ e≤D+514*C*L^2*(ρ+centralF1 u+g*D+B) := by
      have hh := le_abs_self (θ e-∑ i∈J,θ (a i))
      linarith only [hh,hθsum,h₁,norm_nonneg (φ e-(b+∑ i∈J,φ (a i)))]
    have hsum : ρ+centralF1 u+g*D+B≤2*L*(D+centralF1 u+ρ) := by
      nlinarith only [mul_le_mul_of_nonneg_right hg1 hD,hB',mul_le_mul_of_nonneg_right hL hD,
        mul_le_mul_of_nonneg_right hL hf,mul_le_mul_of_nonneg_right hL hρ,show 0≤L*centralF1 u by positivity,show 0≤L*ρ by positivity]
    have hsum' := mul_le_mul_of_nonneg_left hsum (show 0≤514*C*L^2 by positivity)
    have hCL3 : 1≤C*L^3 := one_le_mul_of_one_le_of_one_le h.Cpos (one_le_pow₀ hL)
    calc
      _ ≤ D+514*C*L^2*(ρ+centralF1 u+g*D+B) := hθdiff
      _ ≤ D+514*C*L^2*(2*L*(D+centralF1 u+ρ)) := add_le_add_right hsum' _
      _ ≤ C*L^3*D+514*C*L^2*(2*L*(D+centralF1 u+ρ)) := add_le_add_left (by simpa using mul_le_mul_of_nonneg_right hCL3 hD) _
      _ = 1029*C*L^3*D+1028*C*L^3*centralF1 u+1028*C*L^3*ρ := by ring
      _ ≤ _ := by
        have h1 : 0≤C*L^3*D := by positivity
        have h2 : 0≤C*L^3*centralF1 u := by positivity
        have h3 : 0≤C*L^3*ρ := by positivity
        nlinarith only [h1,h2,h3]
  · have hs : centralCapNorm s≤g+∑ i∈J,z i := (central_cap_add _ _).trans
      (add_le_add_right (central_cap_sum _ _) _)
    have he' := central_cap_sub_le herr
    have hφb := h.φbound e
    change centralCapNorm e≤ρ+centralCapNorm s at he'
    change centralCapNorm s≤g+∑ i∈J,z i at hs
    nlinarith only [he',hs,hφb]

end ChaosF.Proofs
