# Rev3 Proposition 5: splitting and integrating the short remainder

These files provide checked estimates for `int_R_small`. The theorem itself remains open.

* **ShortAverageShell** keeps the relative speed in the score at a near visit.
  It proves the resulting uncentred short (B) envelope and the two **anchored**
  Lipschitz bounds for the centred (P) primitive. In particular a spatial
  derivative of the kernel retains the speed factor, whereas differentiating the
  score does not.
* **ShortAveragePairCost** applies the gradient estimate to the **sum** of the
  primitive increments. It does not assert that totalized Lean gradients add
  when the shell primitives are merely Lipschitz. It then restricts the pair
  sum to ordered pairs with an omitted endpoint, as in `Rlong`.
* **ShortAverageVerySlow** uses a single occupation cylinder to count all close
  very-slow visitors in a row. Its radius and cardinality bounds are independent
  of how many smaller shells are visited.
* **ShortAverageFar** builds clipped per-shell row bounds from arbitrary-radius
  visit times. Its power bounds distinguish a large radius from a large
  relative speed; a larger tube on the unshifted marks is also supported.
* **ShortAverageAssemblyAux** compares reference visit time to a translated
  actual tube, integrates that envelope in each block, and provides lower-integral
  finite sums and time covers. The scale bound for the retained graph is
  (p/(Nharepsilon)le L^{-1/4}) for (h=L^{-13}), including the extended
  range of cutoff exponents.

## Still to connect

1. Obtain common measurable good-time events, under the actual law and stopped
   before the likelihood threshold, for the shift, acceleration, omitted-set
   size and fixed-time row bounds. Use the existing exceptional-time Fubini
   estimate, rather than assuming sectionwise exceptional sets can be
   combined measurably. Use the uniform polynomial envelope on remaining times.
2. On each near moderate-speed shell transfer the reference visit to the
   actual continued path, then to the block-start encounter graph. Fix a
   representative relative speed for each contributing pair and compare all
   its visits within the block to that speed. Use the anchored geometry to
   retain the factor (meta) in the spatial error.
3. Charge sparse edges by the omitted-row bound, charge the two-exceptional-end
   edges by the integrated shell bound, and sum in shells and blocks. Keep
   the small centring cost separate at every stage.

Neither this note nor the component checks certify the natural-language paper
or the complete Proposition 5.
