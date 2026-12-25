module
public import ChaosF.Section4.Proofs.FrameNearAssembly

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical

/-- Absorption of all fixed constants with half of the least power gain. -/
theorem frame_near_finish_bound {N : ℕ} (hN : 2≤N) {T p h τ cs cm cf co d : ℝ}
    (hT : 0≤T) (hp : 0≤p) (hh : 0≤h) (hτ : 0≤τ)
    (hds : d≤cs) (hdm : d≤cm) (hdf : d≤cf) (hdo : d≤co)
    (hAbs : 6*T+10≤(N:ℝ)^(d/2))
    (m g : ℕ) (hm : (m:ℝ)*h≤2*(T+1)) (hg : (g:ℝ)*τ≤2*T+3)
    (Q P₀ Pt : ℝ)
    (hP₀ : |P₀|≤(N:ℝ)^(-cm)*p) (hPt : |Pt|≤(N:ℝ)^(-cm)*p)
    (hQ : |Q|≤(N:ℝ)^(-co)*p+(m:ℝ)*((N:ℝ)^(-cs)*(p*h)+(N:ℝ)^(-cm)*(p*h))+
       |P₀|+|Pt|+(g:ℝ)*((N:ℝ)^(-cf)*(p*τ))) :
    |Q|≤(N:ℝ)^(-(d/2))*p := by
  have hn : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hn0 : 0<(N:ℝ) := by linarith
  let δ := (N:ℝ)^(-d)
  have hδ : 0≤δ := Real.rpow_nonneg hn0.le _
  have hs : (N:ℝ)^(-cs)≤δ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hmid : (N:ℝ)^(-cm)≤δ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hf : (N:ℝ)^(-cf)≤δ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have ho : (N:ℝ)^(-co)≤δ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have h1 := mul_le_mul_of_nonneg_right ho hp
  have h2 := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hs (mul_nonneg hp hh))
      (mul_le_mul_of_nonneg_right hmid (mul_nonneg hp hh))) (show 0≤(m:ℝ) by positivity)
  have h3 := hP₀.trans (mul_le_mul_of_nonneg_right hmid hp)
  have h4 := hPt.trans (mul_le_mul_of_nonneg_right hmid hp)
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (mul_nonneg hp hτ)) (show 0≤(g:ℝ) by positivity)
  calc
    _ ≤ δ*p+(m:ℝ)*(δ*(p*h)+δ*(p*h))+δ*p+δ*p+(g:ℝ)*(δ*(p*τ)) :=
      hQ.trans (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5)
    _ ≤ (6*T+10)*δ*p := frame_near_sum_rates hT hp hδ hm hg
    _ ≤ (N:ℝ)^(d/2)*δ*p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAbs hδ) hp
    _ = _ := by dsimp [δ]; rw [←Real.rpow_add hn0]; congr 2; ring

end ChaosF.Proofs
