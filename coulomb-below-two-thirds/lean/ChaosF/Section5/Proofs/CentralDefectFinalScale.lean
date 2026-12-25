module
public import ChaosF.Section5.Proofs.CentralDefectOmitScale
public import ChaosF.Section5.Proofs.CentralDefectTailScales

@[expose] public section
namespace ChaosF.Proofs
open S5 Filter

theorem central_defect_final_absorb (B M C₀ A d₀ : ℝ) (k m : ℕ)
    (hB : 0<B) (hM : 0≤M) (hC₀ : 1≤C₀) (hA : 0<A) (hd₀ : 0<d₀) :
    ∃ c : ℝ,0<c ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N→∀ (Bs : ℕ→ℝ) (Q : Piece),Q.Ok N Bs→Q.Central N→
      let K := C₀*logScale N^k
      let h := scH N
      let p := likelihoodScale N
      let L := (N:ℝ)^(-(eta/800))*(p*h)
      8*(L+(N:ℝ)^(-100:ℤ)*((N:ℝ)^3*M))+B*((N:ℝ)^(-d₀)*(p*h))+
        2*(A*logScale N^m*pPlus h N)*(B*Q.U N*K^2*(1+Q.m N))≤(N:ℝ)^(-c)*(p*h) := by
  let d := min (eta/800) d₀ / 2
  have hd : 0<d := div_pos (lt_min (by norm_num [eta]) hd₀) (by norm_num)
  have hdε : d<eta/800 := by have := min_le_left (eta/800) d₀; unfold d; linarith [show 0<eta/800 by norm_num [eta]]
  have hdd₀ : d<d₀ := by have := min_le_right (eta/800) d₀; unfold d; linarith
  have hd1 : d≤1 := hdε.le.trans (by norm_num [eta])
  have hd100 : d<100000*eta := hdε.trans (by norm_num [eta])
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small 32 (eta/800-d) 1 0 (sub_pos.mpr hdε) one_pos)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (4*B) (d₀-d) 1 0 (sub_pos.mpr hdd₀) one_pos)
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (32*A*B*C₀^2) (100000*eta-d) 1 (m+2*k) (sub_pos.mpr hd100) one_pos)
  obtain ⟨N₄,hN₄⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (32*M) 95 1 0 (by norm_num) one_pos)
  refine ⟨d,hd,N₁+N₂+N₃+N₄,?_⟩
  intro N hN h2 Bs Q hQ hc K h p L
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hp : 0<p := Real.rpow_pos_of_pos hn _
  have hlog : 0≤logScale N := zero_le_one.trans (mid_logScale_one_le N h2)
  have hC₀0 : 0≤C₀ := zero_le_one.trans hC₀
  let Z := (N:ℝ)^(-d)*(p*h)
  have hZ : 0≤Z := by unfold Z; positivity
  have h1 : 32*L≤Z := by
    have ht := hN₁ N (by omega)
    simp only [pow_zero,mul_one] at ht
    have he : (N:ℝ)^(-(eta/800-d))*(N:ℝ)^(-d)=(N:ℝ)^(-(eta/800)) := by rw [←Real.rpow_add hn]; congr 1; ring
    have hh := mul_le_mul_of_nonneg_right ht hZ
    unfold L Z at *
    rw [←he]
    nlinarith only [hh]
  have h2' : 4*B*((N:ℝ)^(-d₀)*(p*h))≤Z := by
    have ht := hN₂ N (by omega)
    simp only [pow_zero,mul_one] at ht
    have he : (N:ℝ)^(-(d₀-d))*(N:ℝ)^(-d)=(N:ℝ)^(-d₀) := by rw [←Real.rpow_add hn]; congr 1; ring
    have hh := mul_le_mul_of_nonneg_right ht hZ
    unfold Z at *
    rw [←he]
    nlinarith only [hh]
  have h3 : 8*(A*logScale N^m*pPlus h N)*(B*Q.U N*K^2*(1+Q.m N))≤Z := by
    have hs := central_omit_scale h2 hQ hc
    have hcoef : 0≤8*A*B*K^2*logScale N^m := by positivity
    have hscale := mul_le_mul_of_nonneg_left hs hcoef
    have ht := hN₃ N (by omega)
    have he : (N:ℝ)^(-(100000*eta-d))*(N:ℝ)^(-d)=(N:ℝ)^(-100000*eta) := by rw [←Real.rpow_add hn]; congr 1; ring
    have hh := mul_le_mul_of_nonneg_right ht hZ
    change (32*A*B*C₀^2*logScale N^(m+2*k)*(N:ℝ)^(-(100000*eta-d)))*Z≤1*Z at hh
    unfold Z at hh ⊢
    have hU : (8*A*B*C₀^2*(logScale N^k)^2*logScale N^m)*(Q.U N*(1+Q.m N)*pPlus h N)≤
      (8*A*B*C₀^2*(logScale N^k)^2*logScale N^m)*(4*(p*h)*(N:ℝ)^(-100000*eta)) := by
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    have heL : (logScale N^k)^2*logScale N^m=logScale N^(m+2*k) := by rw [←pow_mul,←pow_add]; congr 1; omega
    rw [←heL] at hh
    rw [←he] at hU
    unfold K
    nlinarith only [hU,hh]
  have hZlow : (N:ℝ)^(-2:ℝ)≤Z := by
    have hd' : (N:ℝ)^(-1:ℝ)≤(N:ℝ)^(-d) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hph : (N:ℝ)^(-1:ℝ)≤p*h := by
      unfold p h likelihoodScale scH powScale
      rw [←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    have h := mul_le_mul hd' hph (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hn.le _)
    rw [←Real.rpow_add hn,show (-1:ℝ)+(-1)=-2 by norm_num] at h; exact h
  have h4 : 32*((N:ℝ)^(-100:ℤ)*((N:ℝ)^3*M))≤Z := by
    have ht := hN₄ N (by omega)
    simp only [pow_zero,mul_one] at ht
    have hm := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hn.le (-2:ℝ))
    rw [one_mul] at hm
    rw [mul_assoc,←Real.rpow_add hn] at hm
    rw [show (-95:ℝ)+(-2)=-97 by norm_num] at hm
    have he : (N:ℝ)^(-100:ℤ)*(N:ℝ)^3=(N:ℝ)^(-97:ℝ) := by
      rw [←Real.rpow_intCast,←Real.rpow_natCast,←Real.rpow_add hn]
      norm_num
    rw [show (N:ℝ)^(-100:ℤ)*((N:ℝ)^3*M)=((N:ℝ)^(-100:ℤ)*(N:ℝ)^3)*M by ring,he]
    exact (by nlinarith only [hm] : 32*((N:ℝ)^(-97:ℝ)*M)≤(N:ℝ)^(-2:ℝ)).trans hZlow
  change _≤Z
  linarith only [h1,h2',h3,h4]

end ChaosF.Proofs
