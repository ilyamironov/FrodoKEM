# Flag and reflection circuits

The [physical encoding](UniformFlag.lean) uses one wire for each possible hit label and one for no hit. A monitor with $t$ probes has $2t+1$ layers. The first-hit bank therefore occupies $2t+2$ qubits. If $w$ is the workspace width, the implementation also reserves $w$ scratch qubits for a single reflection.

| Operation | Implementation | Elementary gates |
|---|---|---:|
| Write hit $j$ | [Swap the no-hit and $j$ wires](UniformFlagWrite.lean) controlled by one workspace bit | 3 |
| Decision sign | Apply $T^4$ on one workspace bit | 4 |
| Hit sign | Apply $X T^4 X$ on the no-hit wire | 6 |
| [Reflection about the initial basis state](UniformFlagPhase.lean) | Compare with the initial word using a ladder of literal-controlled Toffolis and undo the ladder after the sign | $\le 6w+6$ |

The swap is an involution. For an empty event, the middle Toffoli is inactive and the CNOTs cancel. The readout checks one wire. The initial reflection is positive only at the specified workspace label **and** an empty hit register. Its complement gets the negative sign. Each Toffoli with a negative literal uses two additional $X$ gates. The ladder restores every scratch bit, including on dirty inputs. Its advertised phase assumes initially zero scratch.

The proofs identify the operations on arbitrary amplitudes at the encoded coordinates. The theorem `elementary` bounds both the register width and each listed gate cost by `flagRate t w`. A complete circuit needs the sum over all its uses.
