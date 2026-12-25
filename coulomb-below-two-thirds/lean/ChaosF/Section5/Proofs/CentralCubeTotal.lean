module
public import ChaosF.Section5.Proofs.CentralCubeDeterministic

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

/-- Assemble actual row cover and distinct/diagonal ball costs after
restriction to one common omission list. Delta dominates all three
small scales: the strict geometric power, positive-test error, and
rare edge error. -/
theorem central_cube_total {N : ℕ} {ι : Type} (S : Finset (Fin N)) (J : Finset ι)
    (W D : Fin N→Fin N→ℝ) (u : Fin N→ℝ) (v : ι→Fin N→ℝ) (K κ δ : ℝ)
    (hK : 1≤K) (hκ : 0≤κ) (hδ : 0≤δ)
    (hW : ∀ i j,0≤W i j) (hD : ∀ i j,0≤D i j)
    (hu : ∀ i,0≤u i) (hv : ∀ l i,0≤v l i) (hcard : (J.card:ℝ)≤K)
    (hrow : ∀ i∈S,u i≤2*K*(κ+∑ l∈J,v l i))
    (hbase : centralOffSum S (fun i j=>W i j*κ*F0 (u i))≤(K+1)*δ)
    (hrare : centralOffSum S (fun i j=>W i j*D i j*κ)≤δ)
    (hcube : ∀ l∈J,centralOffSum S (fun i j=>W i j*F1 (v l i))≤12*K^7*δ)
    (hmix : ∀ l∈J,centralOffSum S (fun i j=>W i j*D i j*(min 1 (v l i)+min 1 (v l j)))≤(8*K^5+2)*δ) :
    centralOffSum S (fun i j=>W i j*(F1 (u i)+D i j*(min 1 (u i)+min 1 (u j))))≤
      10000*K^14*δ := by
  have hK0 := zero_le_one.trans hK
  have hK' : 1≤2*K := by linarith
  have hc' : (J.card:ℝ)≤2*K := hcard.trans (by linarith)
  have hsum := central_cube_sum S J W D u v (2*K) κ hK' hκ hW hD hu hv hc' hrow
  have hcube' : ∑ l∈J,centralOffSum S (fun i j=>W i j*F1 (v l i))≤12*K^8*δ := by
    calc
      _ ≤ ∑ _l∈J,12*K^7*δ := sum_le_sum hcube
      _ = (J.card:ℝ)*(12*K^7*δ) := by simp
      _ ≤ K*(12*K^7*δ) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hmix' : ∑ l∈J,centralOffSum S (fun i j=>W i j*D i j*(min 1 (v l i)+min 1 (v l j)))≤10*K^6*δ := by
    have hK5 : 1≤K^5 := one_le_pow₀ hK
    have hg : (8*K^5+2)*δ≤10*K^5*δ := mul_le_mul_of_nonneg_right (by linarith) hδ
    calc
      _ ≤ ∑ _l∈J,10*K^5*δ := sum_le_sum fun l hl=>(hmix l hl).trans hg
      _ = (J.card:ℝ)*(10*K^5*δ) := by simp
      _ ≤ K*(10*K^5*δ) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hk2 : K^2≤K^14 := pow_le_pow_right₀ hK (by norm_num)
  have hk1 : K≤K^14 := by simpa using (pow_le_pow_right₀ hK (show 1≤14 by norm_num))
  have hk7 : K^7≤K^14 := pow_le_pow_right₀ hK (by norm_num)
  refine hsum.trans ?_
  calc
    _ ≤ 2*(2*K)*((K+1)*δ)+(2*(2*K)^2)^3*(12*K^8*δ)+2*(2*K)*δ+(2*K)*(10*K^6*δ) :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbase (by positivity))
        (mul_le_mul_of_nonneg_left hcube' (by positivity))) (mul_le_mul_of_nonneg_left hrare (by positivity)))
        (mul_le_mul_of_nonneg_left hmix' (by positivity))
    _ = (4*K^2+8*K+6144*K^14+20*K^7)*δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hk2,hk1,hk7,show 0≤K^14 by positivity]) hδ

end ChaosF.Proofs
