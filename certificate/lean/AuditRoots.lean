import Hilbert16.Paper.RootCertification
import Lean

#print axioms Hilbert16.Certificate.derivative_endpoint_arithmetic_certificate
#print axioms Hilbert16.Certificate.finite_acceptance
#print axioms Hilbert16.root_certification

open Lean in
run_cmd do
  for decl in #[``Hilbert16.Certificate.derivative_endpoint_arithmetic_certificate,
      ``Hilbert16.Certificate.finite_acceptance, ``Hilbert16.root_certification] do
    let axioms ← collectAxioms decl
    let unexpected := axioms.filter fun name =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains name
    unless unexpected.isEmpty do
      throwError "{decl}: unexpected axioms {unexpected}"
