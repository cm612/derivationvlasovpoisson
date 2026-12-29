module

public import RieszChaos.ProofsB.VarSup.ShiftProfile
public import RieszChaos.Main.ProcessData
public import RieszChaos.Infra.TV

@[expose] public section

open Filter
open scoped Topology Asymptotics

namespace RieszChaos.ProofsB

/-- The unshifted dichotomy implies fixed-time necessity for samples drawn
from any earlier profile time. -/
theorem varSup_shift_fixed
    (hmain : ∀ {α T : ℝ} {f : ℝ → Phase → ℝ},
      (hα1 : 1 < α) → (hαmax : α ≤ maxSubcriticalAlpha) →
      (hbase : BaseProfile α T f) →
      (hstrong : shortProofThreshold ≤ α → StrongProfile α T f) →
      (S : (N : ℕ) → ℝ → Config N → Config N) →
      (_hS : ∀ N, IsRieszParticleFlow α (S N)) →
      ∀ {t : ℝ}, (ht : t ∈ Set.Ioc 0 T) → (k : ℕ → ℕ) → (hk : ∀ N, k N ≤ N) →
      Tendsto (fun N : ℕ => tvDistPaper
        (marginalLaw (S N) (f 0) t (k N) (hk N)) (productLaw f t (k N)))
        atTop (𝓝 0) ↔
      (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)))
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N))
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (hst : s < t) (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N) :
    Tendsto (fun N : ℕ => tvDistPaper
      (firstKMarginal (pushforwardLaw (S N (t - s)) (initialProductLaw (f s) N)) (k N) (hk N))
      (productLaw f t (k N))) atTop (𝓝 0) →
    (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  have ha : IsRieszExponent α :=
    ⟨hα1, by rw [maxSubcriticalAlpha_eq] at hαmax; linarith⟩
  have hs' : s ∈ Set.Ico 0 T := ⟨hs.1, hst.trans_le ht.2⟩
  have ht' : t - s ∈ Set.Ioc 0 (T - s) :=
    ⟨sub_pos.mpr hst, sub_le_sub_right ht.2 s⟩
  have h := (hmain hα1 hαmax (varSup_shift_profile ha hbase hs')
    (fun hα => varSup_shift_strong ha (hstrong hα) hs') S _hS ht' k hk).mp
  have heq : s + (t - s) = t := by ring
  simpa only [add_zero, heq, productLaw, marginalLaw, particleLaw] using h

end RieszChaos.ProofsB
