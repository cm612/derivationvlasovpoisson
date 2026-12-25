module

public import ChaosF.Section7.Proofs.OutImpDiscard

/-! # The truncation threshold and Bernstein terms -/

@[expose] public section
namespace ChaosF.Proofs

private lemma out_imp_rate_real {x p q h D L C A : ℝ} (hp : 0<p) (hq : 0<q) (hh : 0<h)
    (hD : 0<D) (hL : 1≤L) (hC : 0<C) (hA : 0<A) (hx : x*q=1) (hscale : q*p≤h*D^2) :
    let V := C*q^2*h*L^3
    let b := 512*(h*D)/p
    let Q := A*p
    5 * (Real.sqrt (x * (4*V) * Q) + (b+b)*Q) + x*(V/b) ≤
      (5*(Real.sqrt (4*C*A)+1024*A)+C)*L^3*(h*D) := by
  intro V b Q
  have hL3 : 1≤L^3 := one_le_pow₀ hL
  have hs : q*p*h ≤ (h*D)^2 := (mul_le_mul_of_nonneg_right hscale hh.le).trans_eq (by ring)
  have hrad : x*(4*V)*Q ≤ 4*C*A*(L^3*(h*D))^2 := by
    calc
      _ = (x*q)*(4*C*A)*(L^3*(q*p*h)) := by unfold V Q; ring
      _ ≤ 1*(4*C*A)*((L^3)^2*(h*D)^2) := by
        rw [hx]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith only [hL3]) hs
          (by positivity) (sq_nonneg _)) (by positivity)
      _ = _ := by ring
  have hr := Real.sqrt_le_sqrt hrad
  rw [Real.sqrt_mul (by positivity : 0 ≤ 4*C*A),Real.sqrt_sq (by positivity)] at hr
  have hb : (b+b)*Q ≤ 1024*A*(L^3*(h*D)) := by
    have he : (b+b)*Q = 1024*A*(1*(h*D)) := by unfold b Q; field_simp; ring
    rw [he]
    gcongr
  have hv : x*(V/b) ≤ C*(L^3*(h*D)) := by
    calc
      _ = (x*q)*(C*L^3)*(q*p*h/(512*(h*D))) := by unfold b V; field_simp
      _ ≤ 1*(C*L^3)*(h*D) := by
        rw [hx]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr
          (by nlinarith only [hs,sq_nonneg (h*D)])) (by positivity)
      _ = _ := by ring
  linarith only [hr,hb,hv]

theorem out_imp_rate {N : ℕ} (hN : 2≤N) {h C A : ℝ} (he : h = sch1 N)
    (hC : 0<C) (hA : 0<A) :
    let V := C * charge N^2 * h * logScale N^3
    let b := 512*(h*scD N)/likelihoodScale N
    let Q := A*likelihoodScale N
    5 * (Real.sqrt (N * (4*V) * Q) + (b+b)*Q) + N*(V/b) ≤
      (5*(Real.sqrt (4*C*A)+1024*A)+C)*logScale N^3*(h*scD N) := by
  obtain ⟨hd,_,hdh,_,_,hs⟩ := out_imp_scales hN he
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  exact out_imp_rate_real (by unfold likelihoodScale; positivity) (by unfold charge; positivity)
    (hd.trans_le hdh) hd (mid_logScale_one_le N hN) hC hA (mul_inv_cancel₀ hn.ne') hs

end ChaosF.Proofs
