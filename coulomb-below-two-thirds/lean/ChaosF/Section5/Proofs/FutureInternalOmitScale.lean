module
public import ChaosF.Section5.Proofs.FutureActualOmit

@[expose] public section
namespace ChaosF.Proofs

/-- Common polynomial-logarithmic constants for the omission count
and the total remaining internal tuple weights. -/
theorem future_internal_omit_scale (N : ℕ) (hN : 2≤N) (K n : ℕ) (a C D Cl r : ℝ) (k ml : ℕ)
    (ha : 0<a) (hC : 0<C) (hD : 0<D) (hCl : 0≤Cl) (hr : 0<r)
    (hK : (K:ℝ)≤35*logScale N^2) (hn : (n:ℝ)≤(a+4)*likelihoodScale N) :
    let p := likelihoodScale N
    let A := S4.aStep N
    let m := (N:ℝ)*scTau N*r^2
    let H := A*(scH N*m+r)
    let M := C*logScale N^20*H
    let s := H/p
    let L := D*logScale N^k
    let Λ := Cl*logScale N^ml
    let C' := 2*35^4*(2*Real.exp 1*C+32*(a+4)*D*Cl^2)
    let k' := 8+max 20 (k+2*ml)
    (2*(K:ℝ)^4)*(2*Real.exp 1*(M/s)+8*n*(4*L*Λ^2))≤C'*logScale N^k'*p ∧
    (2*(K:ℝ)^4)*(2*Real.exp 1*M+8*n*(4*L*Λ^2*s))≤C'*logScale N^k'*H := by
  intro p A m H M s L Λ C' k'
  obtain ⟨hh,hτ,_,_,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  have hA := zero_lt_one.trans_le (future_aStep_lower N hN).1
  have hlog := mid_logScale_one_le N hN
  have hH : 0<H := by unfold H m; positivity
  have hs : 0<s := by unfold s; positivity
  have he : M/s=C*logScale N^20*p := by unfold M s; field_simp
  have hL : 0≤L := by unfold L; positivity
  have hΛ : 0≤Λ := by unfold Λ; positivity
  have hpow : logScale N^20≤logScale N^(max 20 (k+2*ml)) := pow_le_pow_right₀ hlog (le_max_left _ _)
  have hpow' : logScale N^(k+2*ml)≤logScale N^(max 20 (k+2*ml)) := pow_le_pow_right₀ hlog (le_max_right _ _)
  have hK' : 2*(K:ℝ)^4≤2*35^4*logScale N^8 := by
    calc
      _ ≤ 2*(35*logScale N^2)^4 := by gcongr
      _ = _ := by ring
  have hB₁ : 2*Real.exp 1*(M/s)≤(2*Real.exp 1*C)*logScale N^(max 20 (k+2*ml))*p := by
    rw [he,show 2*Real.exp 1*(C*logScale N^20*p)=(2*Real.exp 1*C)*logScale N^20*p by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hp.le
  have hB₂ : 8*n*(4*L*Λ^2)≤(32*(a+4)*D*Cl^2)*logScale N^(max 20 (k+2*ml))*p := by
    calc
      _ ≤ 8*((a+4)*p)*(4*L*Λ^2) := by gcongr
      _ = (32*(a+4)*D*Cl^2)*logScale N^(k+2*ml)*p := by unfold L Λ; rw [pow_add,pow_mul]; ring
      _ ≤ _ := by gcongr
  have hB₁' : 2*Real.exp 1*M≤(2*Real.exp 1*C)*logScale N^(max 20 (k+2*ml))*H := by
    unfold M
    rw [show 2*Real.exp 1*(C*logScale N^20*H)=(2*Real.exp 1*C)*logScale N^20*H by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hH.le
  have hB₂' : 8*n*(4*L*Λ^2*s)≤(32*(a+4)*D*Cl^2)*logScale N^(max 20 (k+2*ml))*H := by
    have h := mul_le_mul_of_nonneg_right hB₂ hs.le
    calc
      _ = (8*n*(4*L*Λ^2))*s := by ring
      _ ≤ _ := h
      _ = _ := by unfold s; field_simp [show p≠0 from hp.ne']
  constructor
  · calc
      _ ≤ (2*35^4*logScale N^8)*
          ((2*Real.exp 1*C)*logScale N^(max 20 (k+2*ml))*p+(32*(a+4)*D*Cl^2)*logScale N^(max 20 (k+2*ml))*p) := by
        exact mul_le_mul hK' (add_le_add hB₁ hB₂) (by positivity) (by positivity)
      _ = _ := by unfold C' k'; rw [pow_add]; ring
  · calc
      _ ≤ (2*35^4*logScale N^8)*
          ((2*Real.exp 1*C)*logScale N^(max 20 (k+2*ml))*H+(32*(a+4)*D*Cl^2)*logScale N^(max 20 (k+2*ml))*H) := by
        exact mul_le_mul hK' (add_le_add hB₁' hB₂') (by positivity) (by positivity)
      _ = _ := by unfold C' k'; rw [pow_add]; ring
end ChaosF.Proofs
