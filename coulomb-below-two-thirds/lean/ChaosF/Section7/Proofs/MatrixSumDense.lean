module
public import ChaosF.Section4.Proofs.SquareSchur

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- Transfer a symmetric testing matrix to the displacement variable.
This identity is exact even when the nonnegative weights W are supported
on a proper subset of the frozen source list. -/
theorem matrix_sum_transfer {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (T : ι→ι→ℝ) (W M : ι→ℝ) (hs : ∀ i j,T i j=T j i) :
    (∑ i∈S,∑ k∈S,W i*T i k*(M i+M k)) =
      ∑ i∈S,M i*(∑ k∈S,T i k*(W i+W k)) := by
  have h (i k : ι) : W i*T i k*(M i+M k)=M i*(T i k*W i)+M k*(T i k*W i) := by ring
  simp_rw [h,sum_add_distrib]
  rw [sum_comm (s:=S) (t:=S) (f:=fun i k=>M k*(T i k*W i))]
  simp_rw [←mul_sum]
  have hswap (i : ι) : (∑ k∈S,T k i*W k)=(∑ k∈S,T i k*W k) :=
    sum_congr rfl fun k _=>congrArg (fun t=>t*W k) (hs k i)
  simp_rw [hswap]
  simp_rw [mul_add,sum_add_distrib,mul_add,sum_add_distrib]

/-- Dense shells of the encounter matrix and light entries of the
step matrix: two Schur inequalities and one Cauchy–Schwarz, on the
unchanged frozen list. Neither bound uses a score identity. -/
theorem matrix_sum_dense_core {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (B T : ι→ι→ℝ) (W s : ι→ℝ) (A D Q H : ℝ)
    (hA : 0≤A) (hD : 0≤D) (hQ : 0≤Q) (hH : 0≤H)
    (hB : ∀ i j,0≤B i j) (hT : ∀ i j,0≤T i j) (hTs : ∀ i j,T i j=T j i)
    (hBr : ∀ i∈S,∑ j∈S,B i j≤A) (hBc : ∀ j∈S,∑ i∈S,B i j≤A)
    (hTr : ∀ i∈S,∑ j∈S,T i j≤D) (hTc : ∀ j∈S,∑ i∈S,T i j≤D)
    (_hW : ∀ i,0≤W i) (_hs : ∀ i,0≤s i)
    (hWs : ∑ i∈S,W i^2≤Q) (hss : ∑ i∈S,s i^2≤H) :
    let M := fun i=>∑ l∈S,B i l*(s i+s l)
    ∑ i∈S,∑ k∈S,W i*T i k*(M i+M k)≤4*A*D*Real.sqrt Q*Real.sqrt H := by
  let M := fun i=>∑ l∈S,B i l*(s i+s l)
  let V := fun i=>∑ k∈S,T i k*(W i+W k)
  change ∑ i∈S,∑ k∈S,W i*T i k*(M i+M k)≤_
  rw [matrix_sum_transfer S T W M hTs]
  change (∑ i∈S,M i*V i)≤_
  have hMs : ∑ i∈S,M i^2≤4*A^2*H := (square_schur S B hB A hA hBr hBc s).trans
    (mul_le_mul_of_nonneg_left hss (by positivity))
  have hVs : ∑ i∈S,V i^2≤4*D^2*Q := (square_schur S T hT D hD hTr hTc W).trans
    (mul_le_mul_of_nonneg_left hWs (by positivity))
  have hcs := sum_mul_sq_le_sq_mul_sq S M V
  have hcs' := hcs.trans (mul_le_mul hMs hVs (sum_nonneg fun i _=>sq_nonneg _) (by positivity))
  have hR : 0≤4*A*D*Real.sqrt Q*Real.sqrt H := by positivity
  have he : (4*A*D*Real.sqrt Q*Real.sqrt H)^2=(4*A^2*H)*(4*D^2*Q) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hH,mul_pow,Real.sq_sqrt hQ]
    ring
  rw [←he] at hcs'
  exact le_of_sq_le_sq hcs' hR

/-- Include the identity term in matT by adding half the identity
to the light matrix: this costs only half a unit of row/column mass. -/
theorem matrix_sum_add_identity {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (B : ι→ι→ℝ) (s : ι→ℝ) (i : ι) (hi : i∈S) :
    ∑ j∈S,(B i j+(if i=j then (1/2:ℝ) else 0))*(s i+s j)=s i+∑ j∈S,B i j*(s i+s j) := by
  simp_rw [add_mul,sum_add_distrib]
  have hsum : ∑ j∈S,(if i=j then (1/2:ℝ) else 0)*(s i+s j)=s i := by
    simp only [ite_mul,zero_mul]
    rw [sum_ite_eq,ite_eq_left hi]
    ring
  rw [hsum,add_comm]

end ChaosF.Proofs
