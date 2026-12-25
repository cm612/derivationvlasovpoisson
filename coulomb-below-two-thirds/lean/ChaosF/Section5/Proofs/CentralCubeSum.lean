module
public import ChaosF.Section5.Proofs.CentralCubeScalar
public import ChaosF.Section5.Proofs.CentralOffSum

@[expose] public section
namespace ChaosF.Proofs
open S5 Classical Finset

theorem central_off_finset_sum {N : ℕ} {ι : Type} (S : Finset (Fin N)) (J : Finset ι)
    (f : ι→Fin N→Fin N→ℝ) :
    centralOffSum S (fun i j=>∑ l∈J,f l i j)=∑ l∈J,centralOffSum S (f l) := by
  unfold centralOffSum
  simp_rw [sum_comm (s:=J)]

/-- Deterministic positive cube and mixed price decomposition. Covers
are charged with each family's own clipped amplitude, while the small
baseline is charged by F0 of the actual row and by the rare edge test. -/
theorem central_cube_sum {N : ℕ} {ι : Type}
    (S : Finset (Fin N)) (J : Finset ι) (W D : Fin N→Fin N→ℝ) (u : Fin N→ℝ)
    (v : ι→Fin N→ℝ) (K κ : ℝ) (hK : 1≤K) (hκ : 0≤κ)
    (hW : ∀ i j,0≤W i j) (hD : ∀ i j,0≤D i j)
    (hu : ∀ i,0≤u i) (hv : ∀ l i,0≤v l i)
    (hcard : (J.card:ℝ)≤K)
    (hrow : ∀ i∈S,u i≤K*(κ+∑ l∈J,v l i)) :
    centralOffSum S (fun i j=>W i j*(F1 (u i)+D i j*(min 1 (u i)+min 1 (u j))))≤
      2*K*centralOffSum S (fun i j=>W i j*κ*F0 (u i))+
      (2*K^2)^3*(∑ l∈J,centralOffSum S (fun i j=>W i j*F1 (v l i)))+
      2*K*centralOffSum S (fun i j=>W i j*D i j*κ)+
      K*(∑ l∈J,centralOffSum S (fun i j=>W i j*D i j*(min 1 (v l i)+min 1 (v l j)))) := by
  have hK0 := zero_le_one.trans hK
  have hs (i : Fin N) (hi : i∈S) := central_cube_cover J (fun l=>v l i) (fun l _=>hv l i) K κ (u i) hK hκ (hu i) hcard (hrow i hi)
  let A := fun i j=>W i j*κ*F0 (u i)
  let B := fun l i j=>W i j*F1 (v l i)
  let C := fun i j=>W i j*D i j*κ
  let E := fun l i j=>W i j*D i j*(min 1 (v l i)+min 1 (v l j))
  calc
    _ ≤ centralOffSum S (fun i j=>2*K*A i j+(2*K^2)^3*(∑ l∈J,B l i j)+2*K*C i j+K*(∑ l∈J,E l i j)) := by
      apply central_off_le
      intro i hi j hj
      have hj' := mem_of_mem_erase hj
      have h₁ := (hs i hi).1
      have h₂ := (hs i hi).2
      have h₃ := (hs j hj').2
      have h := mul_le_mul_of_nonneg_left (add_le_add h₁
        (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (hD i j))) (hW i j)
      refine h.trans_eq ?_
      unfold A B C E
      simp only [mul_add,sum_add_distrib,←mul_sum]
      ring
    _ = _ := by
      rw [central_off_add,central_off_add,central_off_add]
      simp only [central_off_mul,central_off_finset_sum,A,B,C,E]

end ChaosF.Proofs
