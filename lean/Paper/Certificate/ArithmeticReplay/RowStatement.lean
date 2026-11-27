import Paper.Certificate.TemplateArithmeticTrace
import Paper.Certificate.TemplateProgram
import Paper.Certificate.DerivativeEndpointCandidates

/-! The unchanged arithmetic certificate at one fixed original bracket index.
Source: `verify_template.py:17–81,99–125` and the complete construction documented in
`DerivativeEndpointArithmeticCertificate.lean`. No additional hypothesis is introduced. -/
namespace Hilbert16.Certificate
open TemplateProgram

/-- One original row, including four traces, two terminal products and all six projections. -/
def derivativeArithmeticRow (k : Fin 183) : Prop :=
      let A := aInterval
      let G := gammaInterval
      let C := coefficientInterval
      let B := exponentInterval
      let U := rightInterval k
      let W : ScaledInterval := ((leftInterval k).1, U.2)
      let (p, (q, (TW, (VW, (TN, VN))))) := derivativeEndpointCandidates k
      ∃ (P : TemplateArithmeticTrace 49 A G C B U false)
        (Q : TemplateArithmeticTrace 49 A G C B (-U.2, -U.1) false)
        (J : TemplateArithmeticTrace 49 A G C B W true)
        (K : TemplateArithmeticTrace 49 A G C B (-W.2, -W.1) true)
        (OP OQ : ScaledInterval),
        Nonempty (ArithmeticReplay (.mul (P.prefix (Fin.last 49)) P.outer OP)) ∧
        Nonempty (ArithmeticReplay (.mul (Q.prefix (Fin.last 49)) Q.outer OQ)) ∧
        OP.1 = p ∧ OQ.2 = q ∧
        J.prefix (Fin.last 49) = TW ∧ J.outer = VW ∧
        K.prefix (Fin.last 49) = TN ∧ K.outer = VN

end Hilbert16.Certificate
