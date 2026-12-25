module
public import ChaosF.Section7.Proofs.W1NearSharedRegimes
public import ChaosF.Section7.Proofs.W1NearOtherRegimes

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
variable {N : ℕ}

/-- Above unit separation the derivative price is qτ². Counting all
fine and past pairs independently already suffices for the distinct
past receiver. -/
theorem w1_near_far_other (𝒮 : Finset (Fin 4→Fin N))
    (Pf Pp : Finset (Fin N×Fin N))
    (h𝒮 : ∀ x∈𝒮,(x 0,x 1)∈Pf ∧ (x 2,x 3)∈Pp)
    (A B τ s C D : ℝ) (hN : 0<N) (hA : 0≤A) (hB : 0≤B)
    (hτ : 0≤τ) (hs : 0≤s) (hC : 0≤C) (hD : 0≤D)
    (hF : A*Pf.card≤C*N*τ) (hP : B*Pp.card≤D*N*s) :
    A*((N:ℝ)⁻¹*τ^2)*B*𝒮.card≤C*D*((N:ℝ)*τ^3*s) := by
  have hcount := w1_near_quad_dense_past 𝒮 Pf (fun _=>Pp) h𝒮 Pp.card (fun _ _=>le_rfl)
  have hcount' : (𝒮.card:ℝ)≤(Pf.card:ℝ)*Pp.card := by exact_mod_cast hcount
  calc
    _ ≤ A*((N:ℝ)⁻¹*τ^2)*B*((Pf.card:ℝ)*Pp.card) := mul_le_mul_of_nonneg_left hcount' (by positivity)
    _ = ((N:ℝ)⁻¹*τ^2)*((A*Pf.card)*(B*Pp.card)) := by ring
    _ ≤ ((N:ℝ)⁻¹*τ^2)*((C*N*τ)*(D*N*s)) := by gcongr
    _ = _ := by field_simp <;> ring

/-- Above unit separation, the single shared-receiver triple may be
completed by at most N choices of the middle mark. -/
theorem w1_near_far_shared (𝒮 : Finset (Fin 4→Fin N))
    (P : Finset (Fin 3→Fin N))
    (h𝒮 : ∀ x∈𝒮,(![x 0,x 1,x 3] : Fin 3→Fin N)∈P)
    (A B τ s m lam C : ℝ) (hN : 0<N) (hA : 0≤A) (hB : 0≤B)
    (hτ : 0≤τ) (hs : 0≤s) (hm : 0≤m) (hlam : 0≤lam) (hC : 0≤C)
    (hAm : A*m≤τ) (hBlam : B*lam≤s)
    (hP : (P.card:ℝ)≤C*((N:ℝ)*m*lam)) :
    A*((N:ℝ)⁻¹*τ^2)*B*𝒮.card≤C*((N:ℝ)*τ^3*s) := by
  have hcount := w1_near_quad_dense_row 𝒮 P (fun _=>Finset.univ)
    (fun x hx=>⟨h𝒮 x hx,Finset.mem_univ _⟩) N (fun _ _=>by simp)
  have hcount' : (𝒮.card:ℝ)≤(P.card:ℝ)*N := by exact_mod_cast hcount
  calc
    _ ≤ A*((N:ℝ)⁻¹*τ^2)*B*((P.card:ℝ)*N) := mul_le_mul_of_nonneg_left hcount' (by positivity)
    _ = A*τ^2*B*P.card := by field_simp <;> ring
    _ ≤ A*τ^2*B*(C*((N:ℝ)*m*lam)) := mul_le_mul_of_nonneg_left hP (by positivity)
    _ = C*N*τ^2*((A*m)*(B*lam)) := by ring
    _ ≤ C*N*τ^2*(τ*s) := by gcongr
    _ = _ := by ring

end ChaosF.Proofs
