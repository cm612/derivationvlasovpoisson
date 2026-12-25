module
public import ChaosF.Section5.Proofs.FutureActualEnergy

@[expose] public section
namespace ChaosF.Proofs
open Finset

/-- Square-witness extension by zero outside the unchanged source list.
The full energy gives the claimed weighted exterior error scale. -/
theorem future_energy_cs {N : ℕ} (hN : 2≤N)
    (J' B' : Fin N→Fin N→ℝ) (S₀ : Finset (Fin N)) (s : Fin N→ℝ)
    (L C Λ m : ℝ) (hL : 0≤L) (hC : 0≤C) (hΛ : 0≤Λ) (hm : 0≤m)
    (hJ : ∀ i j,0≤J' i j) (hJrow : ∀ i,∑ j,J' i j≤L)
    (hB : ∀ i j,0≤B' i j) (hBs : ∀ i j,B' i j=B' j i)
    (hsq : ∑ i∈S₀,s i^2≤Λ*scH N)
    (henergy : (∑ i : Fin N,(∑ j,J' i j)*((∑ k,B' i k)^2+∑ k,B' i k*(∑ l,B' k l)))≤
      C*((N:ℝ)*m*(charge N/(scH N*scd N^2))^2+likelihoodScale N*(charge N/scd N^3)^2)) :
    let s' := fun i=>if i∈S₀ then s i else 0
    scH N^2*(∑ i : Fin N,(∑ j,J' i j)*∑ l,B' i l*(s' i+s' l))≤
      2*Real.sqrt (L*C*Λ)*(scH N^2*(charge N/scd N^3)*(scd N/scH N)*Real.sqrt ((N:ℝ)*m*scH N)
        +scH N*likelihoodScale N*(charge N/scd N^2)) := by
  classical
  intro s'
  let h := scH N
  let d := scd N
  let q := charge N
  let p := likelihoodScale N
  let X := C*((N:ℝ)*m*(q/(h*d^2))^2+p*(q/d^3)^2)
  let J := fun i=>∑ j,J' i j
  let b := fun i=>∑ j,B' i j
  obtain ⟨hh,_,hd,hq,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  have hX : 0≤X := by unfold X; positivity
  have hs' : ∑ i : Fin N,s' i^2≤Λ*h := by
    have he : (∑ i : Fin N,s' i^2)=∑ i∈S₀,s i^2 := by
      rw [show S₀=univ.filter (fun i=>i∈S₀) by ext i; simp,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i∈S₀ <;> simp [s',hi]
    rw [he]; exact hsq
  have hc := future_matrix_cs (univ : Finset (Fin N)) J b s' B' L X (Λ*h) hL hX (by positivity)
    (fun i _=>⟨sum_nonneg fun j _=>hJ i j,hJrow i⟩) (fun i _ j _=>hB i j)
    (fun i _=>by unfold b; apply sum_congr rfl; intro j _; exact hBs i j) hs' henergy
  have he : (∑ i : Fin N,J i*∑ l,B' i l*(s' i+s' l))=
    (∑ i : Fin N,J i*b i*s' i)+(∑ i : Fin N,∑ l,J i*B' i l*s' l) := by
    simp_rw [mul_add,sum_add_distrib,mul_add,sum_add_distrib,← sum_mul,mul_assoc]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
  have ha := mul_le_mul_of_nonneg_left hc (sq_nonneg h)
  change h^2*(∑ i : Fin N,J i*∑ l,B' i l*(s' i+s' l))≤_
  rw [he]
  refine ha.trans ?_
  have hscale := future_matrix_cs_scale N hN m (L*C*Λ) hm (by positivity)
  have hsqrt : h^2*(2*Real.sqrt (L*X)*Real.sqrt (Λ*h))=
    2*(h^2*Real.sqrt ((L*C*Λ)*((N:ℝ)*m*(q/(h*d^2))^2+p*(q/d^3)^2))*Real.sqrt h) := by
    unfold X
    rw [Real.sqrt_mul hL,Real.sqrt_mul hC,Real.sqrt_mul hΛ,Real.sqrt_mul (by positivity : 0≤L*C*Λ),
      Real.sqrt_mul (by positivity : 0≤L*C),Real.sqrt_mul hL]
    ring
  rw [hsqrt]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hscale (show 0≤(2:ℝ) by norm_num)
end ChaosF.Proofs
