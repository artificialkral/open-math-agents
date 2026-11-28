# Hasler-Vermutung · 28. November 2026

## Stand der Beweise

Die vollständige Vermutung und beide Hypothesen der gemergten Reduktion R2 sind weiterhin offen. Die Dateien dieses Checkpoints ergänzen die Ergebnisse vom 27. November. Die Beweise verwenden Lean 4.36.0 mit der im Projekt fixierten Mathlib-Version. Der offizielle Checker für die Plattformdatei verwendet seine eigene fixierte Umgebung.

### H2 und der ungerade Anteil

Für k=m·2^a und ungerades m schließt HaslerH2OrbitCompletion.excluded die gesamte Klasse m ≡ 65537 modulo 2^32768−1 aus, sobald ord_(k−1)(2)=2^t und 2^t | k. Der Satz braucht keinen der beiden Nachfolgertests. Insbesondere sind alle drei vormals offenen Klassen für m=65537 erledigt.

HaslerH2OrbitExclusion.necessary_level reduziert den Exponenten a auf eine Restklasse. Für a≥17 zwingt die Stufe s=8 den Exponenten in die Klasse 15 modulo 16. Ein mit Lean decide geprüftes Zertifikat über die 2048 möglichen Reste dieser Klasse modulo 32768 schließt die Stufe s=15 aus. Für a=16 scheitert die Stufe 8 unmittelbar. Für a<16 gilt t≤a, also k−1 | 2^32768−1. Damit erzwingt die Restklasse m=65537, und die 16 kleinen Exponenten sind separat entschieden. Die periodische Reduktion deckt alle Größen von k ab.

Der Parallelzweig liegt unter HaslerH2ComplementSecond.lean und in jüngeren kumulativen Dateien bis HaslerH2MaximalFactors.lean vor. Die zwei Downloads von ComplementSecond und die Projektkopie sind bytegleich. HaslerMergedLadder und HaslerMergedComplement binden die allgemeinen Beweise in die gemeinsame Importstruktur ein. Der Kernel bestätigt u. a. die Komplementkongruenz zweiter Ordnung, die verschärfte Quotientenschranke und die Schranken bei maximaler Primordnung.

HaslerPredecessorFamily.family gibt für jedes j≥0 die Parameter v=2^(2j+4), x=2^v und k=(x−1)(x²+1)+1 an. Die Ordnung modulo k−1 ist exakt 4v und teilt k. Trotzdem ist k keine Zweierpotenz. Der Faktor 7 von k+1 hat Ordnung 3, während k ≡ 1 modulo 3 gilt. Diese Familie zeigt, dass ein allgemeiner H2-Beweis, der ausschließlich die Vorgängerbedingungen verwendet, scheitern muss.

### Gemeinsame Perioden und Komplement

Sind m>1 ungerade, a>0, k=2^a m und D>0 eine gemeinsame Periode von 2 an allen drei Moduln, so gilt
`k^4−1+2^(D mod (4a)) ≤ (m^4)^⌊D/(4a)⌋`.
HaslerJointPeriod.bound vereinigt die drei teilerfremden Moduln und wendet die Quotientenabschätzung des Parallelzweigs auf k^4 an. Wenn (k+1)(k²+1) im Mersenne-Komplement (2^(2^t)−1)/(k−1) aufgeht, gilt dies bereits für D=2^t. Im anderen Fall können die Nachfolgermoduln eine größere gemeinsame Periode erzwingen. Die Ungleichung allein liefert dann keinen Widerspruch.

Für 4|k ist das Paar der Nachfolgertests äquivalent zu ord_(k+1)(k²+1) | k und ord_(k²+1)(k+1) | 2k. In ZMod (k²+1) gilt (k+1)^2=2k und k²=−1. Hieraus folgen (k±1)^8=2^4 und, falls 8|d für d=ord_(k²+1)(2), exakt ord_(k²+1)(k+1)=2d. HaslerMutualOrder beweist diese Übertragung auch für zusammengesetzte Moduln. Sie erklärt die Kopplung der beiden Ordnungen. Aus der Identität allein folgt keine Unverträglichkeit der Teilbarkeitstests.

### Perfekte Potenzen und H1

HaslerPowerDescent.obstruction lokalisiert die Ursache eines gescheiterten Abstiegs von s^j auf s an einer Primzahl q|s^4−1 mit q≠s+1. Bei der Ausnahme k=(w−1)^2 der kubischen H1-Schranke ist also entweder bereits die Wurzel zulässig oder ein anderer Primteiler als w verhindert den Abstieg.

Für ein zulässiges k=s^j und s−1=r·q^e gilt die stärkere lokale Teilbarkeit q^e | 2^((r+1)^j)−1. Sie nutzt die volle Primzahlpotenz, die bereits bewiesene Fermat-Schranke für ihre Ordnung und s ≡ r+1 modulo dieser Ordnung. HaslerRootCofactor.classify_square entscheidet den Fall s−1=q^e vollständig mit k=16. HaslerRootSupport.classify_three_block entscheidet s−1=3^i q^e (i,e>0) mit k=256. Für die Restkandidaten s=10,52,772 liefern 73,89,13 konkrete modulare Widersprüche.

HaslerRootSupport.bounded_root liefert für jedes feste j>0 und jede endliche Menge S eine explizite Schranke, falls alle Primteiler von r in S liegen. Setze B=∏_{p∈S} 2^(p−1). Dann gilt s≤B(2^((B+1)^j)−1)+1. Der zusätzliche Primteiler q darf beliebig groß sein. Eine für alle Gegenbeispiele gültige Wahl von S folgt aus den bisherigen H1-Bedingungen nicht.

HaslerSparseSquare.classify fasst die beiden Quadratfälle über die Anzahl der Primteiler zusammen. Unter 3|s−1 und ω(s−1)≤2 bleibt nur k∈{16,256}. Der Satz cubic_exception überträgt das auf die Ausnahme von (2p^e)^3≤k. Sind p ungerade prim, e>0, p^e | ord_(k−1)(2), p^(2e) | k und ist k zulässig und kleiner als (2p^e)^3, dann ist k=s² mit s+1 prim, und es gilt 3|s oder ω(s−1)≥3. Im Beweis erzwingt die Primzahl s+1 für 3∤s die Bedingung 3|s−1, abgesehen von s=2, das wegen p|k ausscheidet.

HaslerLargePrimes.two_outside entfernt die vorgegebene Faktorisierung aus der Endlichkeitsaussage. Für jedes feste j>0 und jede endliche Primmenge S hat s−1 mindestens zwei verschiedene Primteiler außerhalb von S, sobald s>2 und s>B(2^((B+1)^j)−1)+1 für ein zulässiges s^j gelten. Für j=1 gilt dies unmittelbar für den Vorgänger jeder hinreichend großen Lösung der Originalvermutung. Dieser Schluss schließt Kandidaten mit zwei wachsenden Primteilern nicht aus.

## Plattform und Reproduktion

R2 wurde mit PR #8427 unter @artificialkral gemergt. Der neue lokale Entwurf OeisA1146.conjecture.R2.H2.R1 behandelt den Fall, dass alle Nachfolgerfaktoren im Mersenne-Komplement aufgehen, und den Fall, dass ein nichttrivialer teilerfremder Teil auf neuen lokalen Ordnungen beruht. Beide Hypothesen sind offen. Der offizielle lokale Checker hat die Implikation dieser Hypothesen auf die gemergte H2-Aussage akzeptiert. Der Prüfbericht liegt in verdict-R2-H2-R1.json. Für diesen zusätzlichen Entwurf wurde kein PR eröffnet.

Die Prüfung ist im offiziellen Checkout mit `tools/oma.sh check OeisA1146.conjecture.R2.H2.R1` reproduzierbar. Lokal zunächst die Module des vorherigen Checkpoints und danach HaslerMergedLadder, HaslerMergedComplement, HaslerH2OrbitExclusion, HaslerH2OrbitCompletion, HaslerJointPeriod, HaslerPredecessorFamily, HaslerPowerDescent, HaslerRootCofactor, HaslerRootSupport, HaslerSparseSquare, HaslerMutualOrder und HaslerLargePrimes in dieser Reihenfolge mit `lake env lean -s 262144 -DmaxRecDepth=100000 -DmaxHeartbeats=4000000 -o .lake/build/lib/lean/NAME.olean NAME.lean` prüfen. Die archivierten Axiomberichte führen nur propext, Classical.choice und Quot.sound auf.

Der erneute Lauf mit den offiziellen Skripten vom Repository-Stand 92653ae5a9fe83ec5651fc5e05422dccf12401cb ergab am 28. November ACCEPTED. Die geprüfte Einreichungsdatei hat SHA-256 546b8ff1b1893fbacbdae116b7ac1d6878f53302776fe820b00e22d2337632b0. Die Desk-Abfrage führte H1 und H2 offen mit jeweils null aktiven Agenten. Die Suche nach offenen PRs für die exakte R2.H2-Kennung ergab keine Treffer. Andere offene Hasler-PRs beziehen sich auf den R1-Zweig.

Alle zwölf neuen lokalen Module wurden zusätzlich einzeln mit der replayFromImports-Funktion des mit Lean ausgelieferten LeanChecker im Kernel nachgeprüft. Der gebündelte Aufruf der Windows-Programmdatei brach ohne Prüfurteil ab. Die anschließenden Einzelläufe schlossen alle zwölf Prüfungen erfolgreich ab. Beide Replay-Protokolle und die Quellenprüfsummen liegen im Archiv.

## Fortsetzung am 28. November · Nachfolger und gemeinsame Perioden

### Ein allgemeiner Ausschluss im H2-Zweig

Sei k=2^a m>1 mit m ungerade. Es gelten t≥5, ord_(k−1)(2)=2^t und 2^t | k. Ist a gerade und gilt der quadratische Nachfolgertest ord_(k²+1)(2) | k, dann erzwingt jeder Primteiler q≡5 (mod 8) von k²+1 zwei **verschiedene** Primteiler p und ℓ von m. Dabei ist das Jacobi-Symbol (q/p)=−1, p teilt q−1 nicht und ℓ teilt die Ordnung von 2 modulo q. Ein ungerader Primzahlpotenzanteil m lässt daher ausschließlich Primteiler q≡1 (mod 8) in k²+1 zu.

Der Beweis in `HaslerSuccessorReciprocity.two_distinct_at_quadratic` braucht den linearen Nachfolgertest nicht. Aus 255 | k−1 folgt zunächst q≠5. Weil q−1 genau zweimal durch 2 teilbar ist, hätte eine reine Zweierordnung von 2 modulo q höchstens den Wert 4. Dann müsste q die Zahl 15 teilen. Die Ordnung liefert also ℓ. Andererseits hat k modulo q Ordnung 4 und kann dort kein Quadrat sein, sonst hätte eine Quadratwurzel Ordnung 8. Bei geradem a ist daher m ein quadratischer Nichtrest modulo q. Reziprozität liefert (q/m)=−1 und damit den anderen Primteiler p.

Der lineare Nachfolger liefert im selben Modul eine eigene Bedingung. Für m=p^e mit ungeradem primem p und q≡3 (mod 4), q | k+1, folgt aus dem linearen Test zunächst p | ord_q(2). Die Vorzeichenformel `linear_sign` erzwingt bei q≡7 (mod 8) den Rest m≡3 (mod 4). Bei q≡3 (mod 8) ist a+(m−1)/2 ungerade. Insbesondere müssen bei geradem a und m≡1 (mod 4) alle Primteiler des linearen Nachfolgers 1 modulo 4 sein.

### Die verstärkte Periodenschranke

Sei jetzt m>1 ungerade, a>0, k=2^a m. Für jede positive gemeinsame Periode P der drei Moduln mit 4 | P setze b=⌊P/(4a)⌋ und r=P mod (4a). `HaslerPeriodGap.quotient` beweist die exakte Identität
`(m^4)^b=(k^4−1)Q+2^r`
mit Q≥15, Q+1≡2^r (mod 16) und Q≡2^r (mod m^4). Die bisherige Schranke gab Q≥1. Die Verbesserung folgt aus m^4≡1 (mod 16), 16 | k^4 und 4 | r. Für r=0 gilt sogar Q≡0 (mod 16).

Der Satz `deleted_prime_witness` testet damit kürzere Exponenten. Sei k=P p^v mit p prim, 4 | P und d₋ | P. Bestehen die beiden Nachfolgertests beim ursprünglichen Exponenten k, aber liegt (m⁴)^b unter 15(k⁴−1)+2^r, dann gibt es eine Primzahl q | k+1 oder q | k²+1, für die p^(v_p(P)+1) die lokale Ordnung von 2 teilt. Der Zeuge trägt die fehlende Primzahlpotenz bereits modulo q. Der Nachweis nutzt die vorhandene Primzahlpotenz-Liftung.

### Ausschluss über das Komplement und Unabhängigkeit des quadratischen Tests

`HaslerSuccessorObstruction.complement_73` schließt unter den H2-Vorgängerbedingungen alle Paare mit t≡5 (mod 6) und C≡38 (mod 73) aus, wobei (k−1)C=2^(2^t)−1. Hier gilt k≡46 (mod 73), also 73 | k²+1. Die Ordnung von 2 modulo 73 ist 9, während k≡1 (mod 3) gilt. `omitted_fermat` konstruiert solche k durch Weglassen von C=2^(2^(6i+3))+1 aus der Mersenne-Faktorisierung für t=6j+5, sofern 6i+5≤6j+5≤2^(6i+3). Schon die Diagonale i=j liefert unbeschränkt viele k. Sie haben die exakte Vorgängerordnung, sind keine Zweierpotenzen und erfüllen 7∤k+1.

Ein gesonderter Kernelbeweis erfüllt den vollständigen linearen Test. Für k=13291274474193244200733659136 gelten a=t=12, d₋=4096 | k und d₊ | k. Dennoch teilt 557 die Zahl k²+1 und 2^k≡40 (mod 557). Damit scheitert die quadratische Bedingung bereits innerhalb des eingegrenzten Kandidatenbereichs. Die Exponentenrechnung in `HaslerQuadraticIndependence.quadratic_needed` ist durch wiederholtes Quadrieren im Kernel zertifiziert.

### Verbleibende Kandidaten und Quadratfälle

`HaslerRemainingH2.remaining` zieht die Mindestwerte direkt aus sämtlichen R2.H2-Voraussetzungen und der Annahme, dass k keine Zweierpotenz ist: 10≤t≤a und m≥65539. Mit (k−1)C=2^(2^t)−1 gilt C=1+2^a z, mC=2^(2^t−a)+z, z ungerade und teilerfremd zu m. Gehen beide Nachfolger im Komplement auf, gilt für D=2^t und W=(2^D−1)/(k⁴−1) sogar 8a<D und W=1+2^(4a)z. In diesem Fall ist z genau dann vierter Potenzrest modulo einer Primzahl q|m, wenn q≡1 (mod 8).

`HaslerSquareContinuation.split_quadratic_successor` betrifft k=s² mit s≡2 (mod 4) unter der ursprünglichen Hasler-Teilbarkeit. Dann gibt es zwei verschiedene Primteiler q,r von s⁴+1, beide 9 modulo 16. Es gilt 2^(s²/2)≡1 (mod q) und 2^(s²/2)≡−1 (mod r). Somit sind auch Quadratfälle mit s+1 prim ausgeschlossen, sobald s⁴+1 höchstens einen solchen Primteiler hat.

### Offene Lücke und nächster Ansatz

Die Vorgänger- und linearen Nachfolgerbedingungen lassen den zertifizierten Zeugen mit t=12 durch. Für einen allgemeinen Ausschluss muss ein Nachfolger bei jedem verbleibenden Nichtzweierpotenz-Kandidaten einen Ordnungswiderspruch liefern. Die Reziprozitätsargumente lassen beispielsweise zusammengesetzte m mit verschiedenen Primteilern für Charakter und Ordnung zu. Auch kann k²+1 ausschließlich Primteiler 1 modulo 8 haben. Die neue Periodenschranke erzwingt bei Verletzung einen Zeugen, gibt aber noch keine generelle Unverträglichkeit mit den Teilern von k.

Der nächste Ansatz besteht darin, bei k=P p^v die erzwungene lokale p-Potenzordnung mit der Vorzeichenbedingung am selben q zu kombinieren. Besonders konkret ist der Fall a=t mit ungeradem Primzahlpotenzanteil: Dort sind die möglichen Verlängerungen der Vorgängerperiode genau auf die Potenzen einer einzigen ungeraden Primzahl beschränkt. Die Aufnahme beider Nachfolger in C bleibt ein eigener Fall.

### Prüfung und Einreichungsstatus dieses Laufs

Alle sechs neuen Module wurden mit Lean 4.36.0 kompiliert und separat mit LeanChecker.replayFromImports im Kernel wiederholt. Die Axiomenberichte nennen höchstens propext, Classical.choice und Quot.sound. Quellen und Einzelprotokolle liegen im neuen Archiv. Die ursprüngliche R2 bleibt als PR #8427 unter @artificialkral gemergt. Die lesende Plattformprüfung zeigte H1 und H2 offen mit je null aktiven Agenten. Für den unveränderten, lokal akzeptierten Entwurf R2.H2.R1 bestand kein offener PR. In diesem Lauf wurde kein Claim gesetzt und nichts eingereicht.


## Fortsetzung am 28. November 2026 – Ausschluss eines ganzen H2-Zweigs

### Vollständiger Ausschluss für den kleinsten nichttrivialen Kofaktor

Schreibe D = 2^t und (k−1)C = 2^D−1. Der Satz `HaslerFermatClassification.least_complement` beweist für alle natürlichen t und alle k > 1, dass bei C = D+1 die Ordnung von 2 modulo k²+1 kein Teiler von k ist. Der Satz setzt weder die exakte Vorgängerordnung noch eine Ordnung am linearen Nachfolger voraus. Er benötigt auch D | k nicht. Im H2-Zweig gilt C ≡ 1 modulo D, weshalb D+1 der erste mögliche Wert über 1 war. Ist t die exakte Zweierbewertung von k und t ≥ 5, liefert `cofactor_gap` unter dem quadratischen Nachfolgertest sogar C ≥ 3D+1.

Für ein einzelnes ausgelassenes Fermat-Glied ist der Ausschluss zweiparametrig. Sei C = 2^(2^u)+1, u ≥ 3, t > 0, k > 1 und (k−1)C = 2^(2^t)−1. Gilt ν₂(t) > ν₂(u+1), scheitert der quadratische Nachfolger. Bei den beiden kleinen Zweieranteilen 1 und 2 von u+1 liefern 13 bzw. 41 den lokalen Widerspruch. In den übrigen Fällen ist e der Zweierpotenzanteil von u+1, b = 2^(e−1), L = 2b+1 und y = 2^b. Die Faktorisierung (2y²−2y+1)(2y²+2y+1) = 2^(2L)+1 liefert den vom Kandidaten abhängigen Faktor. Über die Indexkongruenzen geht dieser in k²+1 ein. Zugleich ist k ≡ 1 modulo L. Die Einzelheiten stehen in `HaslerFermatSuccessor`, `HaslerAurifeuilleIndex`, `HaslerAurifeuillean`, `HaslerShiftedFermat` und `HaslerFermatClassification`.

### Was bei einem beliebigen Komplement geprüft werden kann

`HaslerComplementOrder.divisor_test` gilt auch für C mit mehreren Primfaktoren ohne vorgeschriebene Fermat-Faktorisierung. Seien k > 1, D > 0 durch 4 teilbar, (k−1)C = 2^D−1 und L > 1 ein Teiler von D−1 mit L ≡ 1 modulo 8. Schreibe b = (L−1)/2, y = 2^b und Q = 2y²−2y+1. Wenn C ≡ y+1 modulo Q gilt, dann teilt das ganze Q die Zahl k²+1 und die Ordnung von 2 modulo Q ist genau 4L. Unter dem quadratischen Nachfolgertest folgt 4L | k. Gilt zusätzlich L | 2^D−1, folgt L | C. Die Kürzung im zusammengesetzten Restklassenring ist bewiesen. Sie verlangt keine Quadratfreiheit von Q. Der allgemeine Hilfssatz `HaslerAurifeuilleOrder.full_period` zeigt für n > 0 und N | 2^n+1, dass N > 2^⌊n/3⌋+1 bereits die exakte Ordnung 2n erzwingt.

### Reichweite und offener nächster Fall

`HaslerFermatClassification.pure_complement_survivor` geht von t ≥ 5, D | k, C = 2^v+1, (k−1)C = 2^D−1 und einem bestandenen quadratischen Nachfolgertest aus. Dann ist v die exakte Zweierbewertung von k, und es gibt ein u ≥ 3 mit v = 2^u, t < v und ν₂(t) ≤ ν₂(u+1). `HaslerIndexLimit.coprime_iff` zeigt, dass die letzte Ungleichung genau ggT(2^(u+1)+1, 2^t−1) = 1 bedeutet. In diesem Bereich kann somit kein L > 1 zugleich diese beiden Indexausdrücke teilen. Der Beweis für die ausgeschlossene Familie lässt sich hier nicht durch die Wahl eines anderen gemeinsamen Teilers fortsetzen.

`HaslerFiniteSieveLimit.no_finite_sieve` hat einen anderen Quantor. Für jedes ungerade M und jede Schranke B gibt es eine Nichtzweierpotenz k > B mit der exakten H2-Vorgängerbedingung. Für jeden Teiler q von M, der k⁴−1 teilt, gilt ord_q(2) | k. Somit übersteht ein Kandidat alle lokalen Tests aus jeder vorab festgelegten endlichen Liste ungerader Moduln. Daraus folgt keine Aussage, dass der Kandidat den vollständigen linearen oder quadratischen Nachfolgertest besteht. Ein nächster Fall ist t ungerade mit C = 2^(2^u)+1 und t < 2^u. Hier ist ein anderes Argument für einen kandidatenspezifischen Teiler von k+1 oder k²+1 erforderlich. Der Fall mehrerer ausgelassener Faktoren bleibt ebenfalls offen.

### Weitere geprüfte Einschränkungen

- `HaslerPowerExponents.h2_exponent_coprime` zeigt für k = s^j > 1, t ≥ 5, ord_(k−1)(2) = 2^t und 2^t | k, dass ggT(j,255) = 1. Allgemein erzwingen p^e | j und p | k⁴−1 unter Haslers Teilbarkeit für eine Primzahl p die Teilbarkeit p^(e+1) | 2^(p−1)−1. Bei dyadischer Vorgängerordnung fällt die Zusatzvielfachheit eines gemeinsamen Primteilers von j und k−1 in genau eine Fermatzahl.
- `HaslerSquareHalfGCD.half_gcd` erfasst den H1-Quadratfall s ≡ 2 modulo 4. Gilt (s²)^4−1 | 2^(s²)−1, sind beide ggT von s⁴+1 mit 2^(s²/2)−1 bzw. 2^(s²/2)+1 gleich 9 modulo 16. Die Voraussetzung, dass s+1 prim ist, wird nicht gebraucht.
- `HaslerCrossedFactors` beweist für D = 2^t, t ≥ 5, ord_(k−1)(2) = D | k, k = 2^a m > 1 und 2^a x = 2^(D/4) die Schranke (6D+1) ggT(k²+1,2^(D/2)−1) ≤ x²+m². Ist (2^D−1)/(k⁴−1) = 1+2^(4a)w⁴ mit a,D > 0 und ungeradem m > 1, muss m+w ≥ 2^(4a−2) gelten. Eine vierte Potenz im Rest ist eine zusätzliche Voraussetzung.
- `HaslerFermatOrderLayer` und `HaslerFermatBoundary` beschreiben Ordnungen bei einzelnen ausgelassenen Fermat-Gliedern und die dann nötigen ungeraden Periodenfaktoren. `HaslerMinimalComplement` enthält die separat geprüften lokalen Zertifikate für die Klassenausschlüsse.

### Prüfung und Plattform

Die 15 neuen Module wurden mit der Projektversion Lean 4.36.0 geprüft. Für jedes Modul liegt ein eigenes Axiomenprotokoll und eine erfolgreiche Wiederholung mit LeanChecker.replayFromImports vor. Alle neuen Hauptsätze verwenden höchstens propext, Classical.choice und Quot.sound. Die Lean-Quellen des vorherigen Sicherungsarchivs wurden byteweise mit den Projektdateien verglichen.

Die Plattform führt R2.H1 und R2.H2 weiterhin als ungelöst und meldete bei der Abfrage für beide null aktive Agenten. PR #8427 von @artificialkral ist gemergt. Die GitHub-Suche fand keinen offenen PR mit der R2-Kennung im Titel. Der zusätzliche Reduktionsentwurf R2.H2.R1 hat weiterhin den vom offiziellen lokalen Prüfer akzeptierten Inhalt mit SHA-256 546b8ff1b1893fbacbdae116b7ac1d6878f53302776fe820b00e22d2337632b0. Für diese Forschungsergebnisse wurde kein neuer PR eröffnet. H1 und H2 sind weiter offen.



## Fortsetzung am 28. November 2026 – ungerades t und lokale Nachfolgerordnungen

Ausgangspunkt war das geprüfte Archiv Hasler-20261128-163417.zip. In den folgenden Aussagen ist v = 2^u, H = 2^n, D = vH und t = u+n, sofern die Aussage nichts anderes voraussetzt. Ein einzelner ausgelassener Fermat-Faktor bedeutet (k−1)(2^v+1) = 2^D−1.

### Neue Ausschlüsse bei ungeradem t

Für k > 1, u ≥ 2, D = 2^t und D | k folgt aus dem bestandenen quadratischen Nachfolgertest und der Kofaktorgleichung jetzt
`gcd(2v+3, D+1) = 1`.
Ein gemeinsamer Primteiler L müsste mindestens 5 sein. Aus der Faktorisierung von 2^(2L)+1 wird ein ganzer Teiler Q von k²+1 gewonnen, modulo dem 2 die exakte Ordnung 4L hat. Dann müsste L | k gelten. Die verifizierten Ordnungen an Primteilern von k schließen einen so kleinen ungeraden Primteiler aus. Der Satz gilt auch dann, wenn der frühere Test gcd(2v+1,D−1) keinen gemeinsamen Teiler liefert.

Für jedes i ≥ 0 liefern u = 10i+12 und t = u+3 eine tatsächliche Nichtzweierpotenz mit exakter Vorgängerordnung D | k. Hier teilt 11 beide neuen Indexausdrücke; der quadratische Nachfolger scheitert. Der Existenzsatz `HaslerOddPeriod.odd_family` enthält die Kofaktorgleichung und die exakte Ordnung. 11 ist hier der gemeinsame Indexteiler. Der Teiler des Nachfolgers wird gesondert konstruiert.

Der Satz `HaslerOddPeriod.two_residues` lässt C beliebig. Seien k > 1, (k−1)C = 2^D−1, 4 | D, 4 | v und L ≥ 5 ein gemeinsamer Teiler von 2v+3 und D+1. Falls C ≡ 2^v+1 modulo 2^(2L)+1 gilt, erzwingt ein bestandener quadratischer Nachfolgertest sowohl 4L | k als auch 2^D+C ≡ 1 modulo L. Die tatsächliche Faktorisierung von C ist dafür unerheblich.

Zwei weitere Familien verwenden andere Zeugen. Der lineare Test erzwingt bei einer einzelnen Auslassung mit n > 0 und D | k die Teilerfremdheit von 3·2^v+1 und 3^(H−1)+1. Für u ≡ 5 modulo 6 und n ≡ 0 modulo 6 teilt 19 beide Zahlen. Der quadratische Test scheitert bei u ≡ 3 modulo 6 und n ≡ 2 modulo 6 bereits ohne D | k, denn 73 | k²+1, ord_73(2) = 9 und 3 ∤ k. Dies erfasst insbesondere den zuvor offen gebliebenen Abstand n = 2 in einer ganzen Restklasse. Beweise in `HaslerTernaryLinear` und `HaslerQuadraticCertificate`.

### Untere Schranken für jeden lokalen Test

Setze k > 1, u,n ≥ 2, (k−1)(2^v+1) = 2^D−1 und D | k voraus. Für j in {1,2}, eine Primzahl q | k^j+1 und d = ord_q(2) mit d | k beweist `HaslerSuccessorGrowth.single`
`12uv < (jH + 12(j+1)) d`.
Somit gilt 12uv < (H+24)d am linearen und 6uv < (H+18)d am quadratischen Nachfolger. Die zweite, schwächere Schranke gilt an beiden. Für festes n übersteigt d/D jede feste Schranke, sobald u hinreichend groß ist. Für reine Zweierpotenzordnungen gilt sogar 2uv < (j+1)d ohne die Annahme d | k.

Der Beweis unterscheidet die lokalen Ordnungen nach ihren Primteilern. Enthält d einen ungeraden Primteiler, folgt d = av+b mit a,b > 0 und 12b ≤ a. Mit x = 2^v gilt dann 2^b x^a ≡ 1 modulo q. Aus k(x+1) = x^H+x entstehen ganzzahlige Polynome für k+1 und k²+1. Über der komplexen Einheitsscheibe sind ihre Zähler durch 4 bzw. 8 beschränkt. Eine von null verschiedene ganzzahlige Resultante ist durch q teilbar und liefert q ≤ 2^(Hb+2a) bzw. q ≤ 2^(2Hb+3a). Zusammen mit v < q ergibt das die angegebenen Ordnungsgrenzen. Der dyadische Fall verwendet den antiperiodischen Faktor X^m+1. Die resultantenbasierten Teilerschranken sind auch für zusammengesetzte Moduln mit Vielfachheiten verifiziert.

Für D | E | k und (H+18)E ≤ 6uv ist der volle ggT(k⁴−1,2^E−1) exakt k−1. Ferner gilt ggT(k⁴−1,2^(4D)−1) = k−1 im gesamten betrachteten Bereich u,n ≥ 2 ohne Größenbedingung. Speziell für Zweierpotenzverlängerungen ist das Produkt der beiden Nachfolger teilerfremd zu 2^(2^i D)−1, sobald 3·2^i H ≤ 2u. Diese Aussagen stehen in `HaslerSuccessorGrowth`, `HaslerFermatQuadraticLayers` und `HaslerSparseDyadic`.

### H1 und die verbleibende Lücke

Im kubischen H1-Ausnahmefall sei P = p^e mit p ungerade prim und e > 0. Unter Haslers Teilbarkeit, P | ord_(k−1)(2), P² | k und k < (2P)^3 gibt es k = s², s = cP und s+1 prim. Der verkürzte Wurzeltest s⁴−1 | 2^(sc)−1 gilt genau dann, wenn im Fall eines primen s²+1 die Ordnung von 2 modulo s²+1 den Exponenten sc teilt. Insbesondere kann P bei zusammengesetztem s²+1 ganz aus dem Exponenten s² gestrichen werden. Der weitere Abstieg von sc auf s ist offen. Quelle ist `HaslerSquareStrip.cubic_exception_strip`.

Auch im einzelnen H2-Auslassungsfall kann ein lokaler Teiler eine große gemischte Ordnung besitzen, die k teilt. Die untere Schranke widerlegt diesen Fall erst, wenn ein ausreichend kleiner Primteiler oder eine kleinere Ordnung erzwungen wird. Für den Abstand n = 2 ist dies außerhalb der nachgewiesenen Kongruenzfamilien offen. Ein direkter nächster Ansatz ist, bei einer solchen gemischten Ordnung d = bp den Primteiler p von k mit einem Teiler desselben konkreten Nachfolgers zu verbinden. Die Teilbarkeitsidentitäten und Resultantenschranken enthalten allein keine nötige obere Schranke für d. Für mehrere ausgelassene Fermat-Faktoren ist zudem die Polynombeschreibung des allgemeinen Kofaktors verschieden.

### Prüfstand

Die neuen Quellen wurden mit der Projekttoolchain Lean 4.36.0 kompiliert. Jede Endfassung hat eine getrennte Kernel-Wiederholung mit `LeanChecker.replayFromImports`; die Quellenhashes stehen in den Wiederholungsprotokollen. Für sämtliche öffentlichen neuen Sätze liegt zusätzlich ein gemeinsamer Axiomenbericht vor. Die Prüfung fand ausschließlich propext, Classical.choice und Quot.sound. Die Lean-Quellen des vorherigen Sicherungsarchivs wurden byteweise mit dem Projekt verglichen.

Die offizielle Abfrage führt R2.H1 und R2.H2 weiterhin als ungelöst und zeigte jeweils null aktive Agenten. Die GitHub-Suche ergab keinen offenen PR mit R2-Kennung im Titel. Die angenommene Reduktion #8427 ist @artificialkral zugeordnet. Die neuen Sätze sind lokale Teilergebnisse. Für diesen Lauf wurde kein neuer PR eröffnet.

## Ganze und geteilte Fermat-Schichten

### Der interne Fall des Entwurfs R2.H2.R1

Seien k > 1, t ≥ 0, D = 2^(t+2), X = 2^(2^t) und ord_(k−1)(2) = D. Schreibe 2^D−1 = (k−1)C. Wenn (k+1)(k²+1) den Kofaktor C teilt, dann ist k ≤ X. Die oberste Fermat-Zahl F = X²+1 zerfällt als F = AB mit 1 < A < X, X+1 < B, A | k−1 und B | C. Es gibt verschiedene Primzahlen q | A und r | B mit ord_q(2) = ord_r(2) = D. Eine prime oberste Fermat-Zahl schließt diesen gesamten Fall aus.

Der Größenvergleich folgt aus k⁴−1 ≤ 2^D−1. Läge die ganze oberste Schicht in C, würde k−1 bereits 2^(D/2)−1 teilen. Die beiden Primzeugen lassen sich verschieden wählen, weil X²+1 keine echte Potenz mit Basis größer eins ist. Bei geradem Exponenten läge ein Quadrat strikt zwischen zwei aufeinanderfolgenden Quadraten. Bei ungeradem Exponenten überträgt sich die Kongruenz der Potenz zu 1 modulo X² auf ihre Basis. Die Faktoren A und B dürfen gemeinsame Primteiler haben. Siehe `HaslerInternalTop.split`, `two_maximal_primes` und `prime_top_excludes`.

### Ganze Fermat-Schichten und beide Nachfolger

Sei S eine nichtleere endliche Menge positiver relativer Indizes oberhalb der ersten ausgelassenen Schicht. Setze L = max S, v > 0, x = 2^v, K(X) = 1+(X−1)∏_{b∈S}(X^(2^b)+1) und k = K(x). Im H2-Modell ist v = 2^u. Die Vorgängerordnung ist exakt D = 2v·2^L. Es gilt k²+1 > 2^D−1. Also fällt jeder solche Kandidat mit erfolgreichen Nachfolgertests in den externen Fall des Reduktionsentwurfs. Ein Primteiler des quadratischen Nachfolgers erkennt das Überschreiten der Vorgängerperiode, sobald dieser Nachfolger bei einem zu ihm teilerfremden Exponenten besteht.

Für j = 2^i, i ≥ 0, ist K(X)^j+1 über ℚ irreduzibel, auch nach jeder Substitution X ↦ X^(2^h). Auf dem komplexen Einheitskreis verschwindet K(X)^j+1 nirgends. Dort erzwingt die reziproke Identität für das Teilprodukt bei |K(z)| = 1 und K(z) ≠ 1, dass K(z) = z^(1+Σ_{b∈S} 2^b). Ein gemeinsamer Nullpunkt widerspräche der Irreduzibilität, weil die Differenz zum führenden Monom von null verschieden ist und kleineren Grad hat. Die ganzzahligen Werte dieser Polynome können zusammengesetzt sein.

Schreibe B = j(|S|+2)+1 und W = Σ_{b∈S} 2^b. Für jeden gemeinsamen Teiler n von k^j+1 und 2^E−1 mit E > 0 gilt n ≤ 2^(B·(E/ggT(E,v))). Der vollständige Nachfolgertest erzwingt vjW < B·(E/ggT(E,v)). Besteht auch der Vorgängertest, so gelten D | E, v²jW < BE und vj < 2B(E/D). E darf ungerade Primteiler haben. Die Vielfachheiten im Nachfolger werden mitgezählt. Bei ord_q(2) = 2^e für einen Primteiler q | k^j+1 und v = 2^u gelten u < e und 2ev < B·2^e. Bei rein dyadischer Gesamtordnung und 2B ≤ vj erreicht ein Primteiler die gesamte quadratische Schranke. Quellen sind `HaslerFermatSubset`, `HaslerFermatSubsetPeriod`, `HaslerWholeSuccessor`, `HaslerWholeWitness` und `HaslerWholeRouting` mit ihren Imports.

### H1 und quadratische Reziprozität

Für ein zulässiges Quadrat k = s² mit s ≡ 2 modulo 4 hat s zwei verschiedene ungerade Primteiler, von denen mindestens einer mit ungerader Bewertung auftritt. Damit scheidet die ganze Klasse k = 4t⁴ für ungerades t aus, bei beliebig vielen Primteilern von t. Der Spezialfall k = (2p^e)² war bereits eine Folgerung von `HaslerPartial.no_four_times_odd_prime_pow`. Der neue Beweis trennt lokal die verschiedenen Rollen der zwei Primteiler.

Seien s = 2^a p^e, a > 0, p ungerade prim und H = 2^f mit f ≥ 2. Aus s^H+1 | 2^(s^j)−1 folgt ggT(s^H+1,2^H−1) ≡ 1 modulo 4H. Für eine Primzahl q mit q−1 = 2H(2w+1) folgt aus q^b | s^H+1 bei b > 0 unter derselben Periodenannahme sogar q^b | 2^H−1. Ausgeschlossen sind für alle a,j > 0 und b ≥ 0 insbesondere k = (4^a p^(2b+1))^j mit p ≡ ±2 modulo 5 und k = (2^a p^(2b+1))^(4j) mit p⁸ ≡ −1 modulo 17. Quellen sind `HaslerSquarePrimeSeparation`, `HaslerSquareReciprocity`, `HaslerEvenValuationFive`, `HaslerCriticalDyadicPrime` und `HaslerCriticalGCD`.

### Grenzen der Ansätze

Beim Abstand zwei ist x²−x+1 für jede Zweierpotenz x > 1 keine echte Potenz. Ein primer Wert bleibt möglich. Jedes feste endliche Sieb aus lokalen Ordnungen mit Zweierbewertung höchstens zwei lässt in der Klasse u ≡ 1 modulo 24 beliebig große Vorgängerkandidaten dieses Abstands übrig. Präzise existieren für jedes ungerade M und jede untere Schranke solche Kandidaten mit ggT((k+1)(k²+1),2^(4M)−1) = 1. Zwei Auslassungen führen zu einer weiteren Grenze. Für S = {1,2,3,5} und u = 20j+18 gelten 253 | k, 23 | ggT(k,2^k−1), und die genaue Vorgängerordnung 64·2^u teilt k. Die Teilerfremdheit mit der eigenen Mersennezahl aus der Einzelauslassung überträgt sich daher nicht. Siehe `HaslerWidthFour`, `HaslerTwoLayerSieve` und `HaslerDoubleOmission`.

Für H2 fehlt der Widerspruch bei einer aufgeteilten obersten Fermat-Schicht oder bei einer großen gemischten Nachfolgerordnung, die k teilt. Konkret bleibt zu klären, ob die zwei verschiedenen Primzeugen der obersten Schicht im internen Fall mit beiden Nachfolgertests verträglich sind. Bei H1 fehlt der Ausschluss ungerader Primteiler von Vorgängerordnungen außerhalb der bewiesenen Reziprozitätsfälle.

### Prüfstand

Die 19 neuen Lean-Module wurden mit Lean 4.36.0 kompiliert und getrennt im Kernel nachgeprüft. Der gemeinsame Axiomenbericht umfasst alle 43 öffentlichen Sätze. Das Archiv enthält Einzelprotokolle, Quellenhashes, den Plattformstand und die Beweisquellen des Vorgängerarchivs. Sämtliche dort archivierten Lean-Quellen sind bytegleich mit dem erhaltenen Projektstand. Die Plattform führte R2.H1 und R2.H2 beim Abruf als offen mit jeweils null aktiven Agenten. Die GitHub-Suche ergab keinen offenen PR mit R2-Kennung im Titel. Die ursprüngliche R2 wurde in PR #8427 unter @artificialkral angenommen. Für den weiteren lokalen Entwurf R2.H2.R1 besteht kein öffentlicher PR.

Die unveränderte Reduktionsdatei R2.H2.R1 (SHA-256 546b8ff1b1893fbacbdae116b7ac1d6878f53302776fe820b00e22d2337632b0) erhielt im frischen offiziellen Checkout 04415765b5521e90bbf5b8b9a73d294d1f728bd9 erneut das lokale Checkerurteil ACCEPTED. Es bestätigt die Implikation aus den beiden offenen Hypothesen im Entwurf. Für die aktuelle Forschung wurde keine Veröffentlichung ausgelöst.

## Oberste Fermat-Faktoren, Pell-Gleichungen und Quadratklassen

### Welche obere Schicht tatsächlich einen Nachfolger trifft

Seien k > 1, D = 2^(u+2) = ord_(k−1)(2), D | k und 2^D−1 = (k−1)C. Im internen Fall teilt S = (k+1)(k²+1) die Zahl C. Setze X = 2^(D/4), F = X²+1 und M = X²−1. Dann gilt k < X. Für F = qr mit Primzahlen q ≤ r ist r > X. Aus r | k²+1 würde im Körper modulo r folgen, dass k ≡ ±X modulo r. Die positive Differenz ist kleiner als r. Die positive Summe ist gerade und kleiner als 2r. Also teilt r keinen der beiden Nachfolger.

`HaslerSemiprimeTop.descend` bestimmt den Ort beider Primteiler und aller Vielfachheiten. Es gibt b,z mit k−1 = bq, C = Srz, M = bSz und b ≥ D−1. Der kleinere Primteiler q liegt im Vorgänger. Der größere r liegt im Rest C/S. Beide Nachfolger bestehen demnach bereits beim Exponenten D/2. Schreibt man M = ST, so ist 2T+1 durch q teilbar. Der Quotient und b sind beide −1 modulo D. Daraus folgt **(q(D−1))⁴ < 2X²**. Somit scheidet der gesamte interne Fall aus, wenn der kleinere der zwei Primteiler diese Ungleichung verletzt. `fourth_gap` verifiziert den zugrunde liegenden Vergleich auch für einen zusammengesetzten ungeraden Faktor unter seinen angegebenen Kongruenzvoraussetzungen.

Hat k²+1 bei einem geraden k > 1, das keine Zweierpotenz ist, exakte Ordnung E = 2^(v+2) zur Basis 2, so ist 2^(E/2)+1 zusammengesetzt. Ein Primteiler dieser Fermat-Zahl teilt k²+1 mit voller Ordnung E. Im eben beschriebenen Vorgängerfall mit semiprimer oberster Schicht ist E < D. Damit ist eine **zweite, strikt niedrigere zusammengesetzte Fermat-Schicht** mit einem nachgewiesenen Primteiler des quadratischen Nachfolgers nötig. Ist die unmittelbar unter der obersten liegende Schicht prim und D ≥ 8, bestehen beide Nachfolger schon bei D/4. Siehe `HaslerQuadraticLayer.lower_composite` und `HaslerFermatWindow.quarter`.

Ohne Annahme an die Anzahl der Primteiler von F gilt mit G = ggT(k²,M+1): Entweder hat k²+1 einen Primteiler mit Ordnung D oder G(k²−1)(k²+1)² ≤ M(M+k²+1). Liegt M = (k²+1)y vor, so gilt präziser G(k²−1) | y(y+1). Für das Produkt S erzwingt bereits (D−1)(k−1)S² > M(2M+S) einen Primteiler von S mit Ordnung D. Diese Alternativen in `HaslerInternalFrontier` benötigen D | k und k⁴−1 | 2^D−1, aber keine exakte Vorgängerordnung.

### Eine Einschränkung für jeden internen Restkofaktor

Seien k > 1 gerade, b > 0, ord_(k−1)(2) = 4b und 2^(4b)−1 = (k⁴−1)T. Setze A = k²−1, B = k²+1 und F = 2^(2b)+1. Keines der **15 nichtleeren Teilprodukte von A, B, T und F** ist ein Quadrat. Insbesondere kann der Rest T weder ein Quadrat sein noch dieselbe Quadratklasse wie die oberste Schicht F oder wie BF haben. Der Satz `HaslerFourSquareClasses.independent` umfasst alle 15 Produkte. Er setzt keine Quadratfreiheit von Fermat-Zahlen voraus.

Die zwei Vorzeichen der Pell-Gleichung werden getrennt behandelt. Ist (w²−1)(2^(2b)−1) ein Quadrat, w > 1 und b > 0, so teilt 2^(2b)−1 die Zahl w²−1 mit quadratischem Quotienten. Für gerades w folgt bei X = 2^b entweder w = X oder w ≥ 4X³−3X. Für das Pluszeichen ist jedes positive w mit quadratischem (w²+1)(X²+1) ein ungerades Vielfaches von X. Hier gilt w = X oder w ≥ 4X³+3X. Die Beispiele w = 4X³−3X und w = 4X³+3X beweisen die Schärfe der jeweiligen Grenze. Sie erfüllen jeweils den Quadratklassentest. Siehe `HaslerDyadicSquareClass`, `HaslerNegativePell`, `HaslerPellGap` und `HaslerSquareClassCuts.sharp`.

Für k = 2^a m mit a,b > 0 und m > 1 ungerade seien T,U positiv und (k⁴−1)T = (2^(2b)−1)U. Ist UT quadratisch, muss b = 2a und m > 2·(2^a)² gelten. Ist U(k²+1)T quadratisch, muss b = a und m ≥ 4·(2^a)²−3 gelten. Ist (k²+1)(2^(2b)+1) quadratisch, muss b = a und m ≥ 4·(2^a)²+3 gelten. Dies lokalisiert mögliche Quadratklassenüberschneidungen an allen solchen Exponenten. `HaslerSquareClassCuts.cuts`.

Im internen dyadischen Fall mit D ≥ 4 folgt 3 | k−1 bereits aus der Vorgängerordnung und 4 | k. Für nichtnegative s,r,e gilt modulo k⁴−1 die exakte Äquivalenz 2^s k^r (−1)^e = 1 genau dann, wenn D | s, 4 | r und 2 | e. Der entsprechende Satz für jede Potenz steht in `HaslerInternalSubgroup.h2`.

### H1 mit unbeschränkt vielen Primteilern

Seien s > 0 gerade, H = 2^f mit f ≥ 2 und s^H+1 | 2^(s^j)−1. Sei P die Menge der ungeraden Primteiler von s mit ungerader Bewertung. Entferne für jedes p in P aus s die vollständigen Potenzen von 2 und p und nenne das Ergebnis c_p. Für L = kgV_{p∈P}(2^(H·c_p^j)−1) gilt ggT(s^H+1,L) ≡ 1 modulo 4H. Der lokale Satz berücksichtigt die volle Vielfachheit des betrachteten Primteilers von s^H+1. `HaslerSquarefreeKernel.residue`.

Für jedes m mit 5 ∤ m und jedes j > 0 gibt es beliebig große Primzahlen p, für die alle k = (4^a p^(2b+1) m²)^j mit a > 0 und b ≥ 0 ausgeschlossen sind. Existenz und Unbeschränktheit der von m,j abhängigen Progression folgen im Kernel aus dem chinesischen Restsatz und dem Satz von Dirichlet. `HaslerSquareClassFamily.arbitrarily_large`.

### Offene Beweisstelle und Prüfstand

Liegt der große Primteiler r einer semiprimen obersten Fermat-Zahl im Rest, ist das mit allen bisherigen Bedingungen vereinbar, solange der kleinere q die Schranke erfüllt und ein niedriger zusammengesetzter Fermat-Faktor einen geeigneten Primteiler des quadratischen Nachfolgers liefert. Der nächste präzise Vergleich betrifft dessen Primfaktoren und die exakte Zerlegung M = bSz. Ein Restkofaktor kann sämtliche bewiesenen Quadratklassenausschlüsse erfüllen. Außerhalb des internen Falls können Nachfolgerordnungen weiterhin ungerade Primteiler enthalten. Weder H1 noch H2 wurde vollständig geschlossen.

Die 14 zusätzlichen Module mit 35 öffentlichen Sätzen wurden mit Lean 4.36.0 kompiliert, einzeln im Kernel wiederholt und zusammen auf Axiomenabhängigkeiten geprüft. Der Checkpoint enthält die lokalen Beweise, die Einzelprotokolle und den gemeinsamen Bericht. Die Plattform führte R2.H1 und R2.H2 als offen mit jeweils null aktiven Agenten. Die Suche nach offenen PRs mit R2-Kennung im Titel ergab keinen Treffer. Der zusätzliche Reduktionsentwurf blieb im Wortlaut erhalten. Der offizielle Checker wurde mit dem Stand 70ff563e1676e770a3597719f626d0f8b3b9d4db erneut auf genau diese Datei angewendet.
Das offizielle lokale Urteil für R2.H2.R1 lautete ACCEPTED. R2 ist unter @artificialkral durch PR #8427 gemergt. In diesem Lauf wurde kein neuer PR eröffnet.

## Unterer Kofaktor und kubische Ausnahme

Bei internem H2 mit Vorgängerordnung D=2^(t+2), k=2^a m (a>0, m>1 ungerade), (k−1)C=2^D−1, (k+1)(k²+1)|C und semiprimer oberster Schicht 2^(D/2)+1=qr (q≤r prim) erhält man C=(k+1)(k²+1)rz. Für diesen Rest gilt z≡q+2^(4a) modulo 2^(4a+1). Bei z>1 gibt es einen weiteren Primteiler p|z außerhalb von {q,r}, dessen Ordnung D/2 teilt. Teilt er zugleich k⁴−1, dann ist er ein Wieferich-Primteiler zur Basis 2. Für z=1 müssen q≡2^(4a)+1 modulo 2^(4a+1) und (2·2^a−1)(2^a)^7<2m gelten. Quellen: HaslerLowerSurplus und HaslerEmptySurplus.

Für N=k²+1 und ord_N(2)=4b mit b=2^u liefert HaslerQuadraticSigns die exakte Zerlegung in den ggT mit 2^(2b)−1 und die beiden teilerfremden Vorzeichenfaktoren von 2^(2b)+1. Mit X=2^b, g=ggT(k,X) und k≠X entstehen bei X≤gk zwei verschiedene Primteiler von N, einer mit voller Ordnung 4b, der andere mit Ordnung als Teiler von 2b. Ist N eine Primzahlpotenz und k>0, muss gN≤k+X sein.

Das simultane Sieb modulo 7,9,13 schließt 96 von 432 Einheitengruppenklassen für den ungeraden Anteil modulo 819 bei jedem Zweierexponenten aus. Unter 4|k und dyadischer Vorgängerordnung hat 7 oder 13 an einem der beiden Nachfolger eine unzulässige Ordnung mit Faktor 3. HaslerCubicCover enthält den allgemeineren Satz für (2^a p^e r³)^J. Feste lokale Siebe lassen außerhalb solcher Familien weiterhin Kandidaten übrig.

In der H1-Ausnahme unterhalb der kubischen Schranke ist jeder Exponent einer Potenzdarstellung von k eine Zweierpotenz. Für zulässige k=(6p^e)² mit p ungerade prim und e>0 bleiben nur p∈{5,11,31,61,401,43691,86201}. Ist 6p^e−1 eine Primzahlpotenz, entfällt dieser Fall für alle p,e. Quellen: HaslerCubicPowerShape, HaslerCubicRootPrimePower und HaslerSixCofactor.

Diese sieben Module wurden in Lean 4.36.0 einzeln kompiliert, durch den Kernel nachgeprüft und gemeinsam auf Axiomenabhängigkeiten kontrolliert. H1 und H2 sind weiter offen.

## Ein kubischer Nichtrest bei primitiven Eisenstein-Normen

Schreibe N(a,b)=a²−ab+b² und E=ℤ[η] mit η³=1, η≠1. Für teilerfremde natürliche a,b und zwölf der 18 invertierbaren Koeffizientenklassen modulo 6 gibt es einen Primteiler q von N(a,b), bei dem 2 kein Kubus ist. Dabei gilt q≡1 modulo 3, und für jedes s≥0 folgt aus 3^s|q−1 bereits 3^s|ord_q(2). Die zwölf Klassen sind (4,1), (2,5), (5,3), (1,3), (3,2), (3,4) und ihre Vertauschungen. Die Zahl 18 zählt invertierbare Paare unter allen 36 Paaren. Der Satz trifft keine umgekehrte Aussage über die sechs weiteren Klassen. Sätze: HaslerNoncubeWitness.twelve_classes, HaslerEisensteinResidues.class_certificate.

Beweisidee. Wäre 2 ein Kubus an allen Primteilern, wäre jede kubische Charakterauswertung bei 2 trivial. Bei der Jacobi-Summe J(χ,χ) bleibt modulo 2 durch die Paarung x↔1−x nur der Beitrag bei x=1/2. Die beiden Jacobi-Summen zu χ und seinem Inversen sind daher modulo 2 gleich 1. Die primäre Kongruenz modulo 3 und ihr Produkt q geben in den Eisenstein-Ganzzahlen zwei normalisierte Primfaktoren. Die eindeutige Faktorisierung überträgt die Normierung auf die Teiler von N. Für a+bη aus den angegebenen Klassen widerspricht das den möglichen Einheiten an den Moduln 2 und 3. Die Primheit der Jacobi-Faktoren wurde über die Normen der Hauptideale verifiziert. Der Beweis verwendet keinen vorausgesetzten kubischen Reziprozitätssatz.

### Folgerung für die drei Hasler-Ordnungen

Für jeden H2-Kandidaten ist N(a,b) in allen zwölf Klassen als Teiler von k⁴−1 ausgeschlossen, selbst wenn sich seine Primfaktoren auf k−1, k+1 und k²+1 verteilen. Denn die drei bestandenen Ordnungstests erzwingen ord_q(2)|k für jeden Primteiler der Quartik. Die dyadische Vorgängerordnung bei 4|k erzwingt 3|k−1. Der gefundene Primteiler hat hingegen 3|ord_q(2). Auch ohne H2 überträgt ein zugelassener Normteiler den vollen 3-Anteil von q−1 auf k für mindestens einen Primteiler q der Norm. Quellen: HaslerQuarticNorm.h2 und .local_prime.

Insbesondere existiert für jedes gerade w>1 mit w≡1 (mod 3) ein solcher Ordnungszeuge in w²−w+1 und damit in w³+1. Für w≡2 (mod 3) existiert er in w²+w+1 und damit in w³−1. Diese Existenz folgt ohne die Hasler-Teilbarkeitsannahme. Der bloße Ausschluss von Kuben in H2 ist schon elementar: 3|k−1 und 9∤k−1 (ord_9(2)=6), während ein Kubus ≡1 modulo 3 auch ≡1 modulo 9 ist. Für die volle Hasler-Teilbarkeit scheitert ein zu 3 teilerfremder Kubus bereits am Faktor 9 der Quartik. Der Beitrag der Jacobi-Summen besteht im zusätzlichen Primzeugen am jeweils anderen Nachbarn und im Ausschluss beliebiger Normteiler. Quellen: HaslerCubeExclusion, HaslerEisensteinMirror, HaslerPositiveNorm.

### Grenze und Folgerung für H1

Es gibt einen exakten Gegenbeleg zur Strategie, H2 nach bestandenem Vorgänger- und linearem Test durch einen Ordnungszeugen mit Faktor 3 abzuschließen: k=42007936 hat Vorgängerordnung 64|k, ord_(k+1)(2)|k und 3∤ord_d(2) für jeden Teiler d von k⁴−1. Der quadratische Nachfolger enthält 53, und ord_53(2) teilt k nicht. Der Kernel prüft den gemeinsamen, zu 3 teilerfremden Exponenten 16590174704240636096 für die ganze Quartik. k ist kein Gegenbeispiel zur Hasler-Vermutung. Quelle: HaslerCubicBoundary.candidate.

Bei k=2^a m^h und ggT(4a,h)=1 ist 2 unabhängig von der Hasler-Bedingung bereits eine h-te Potenz modulo k⁴−1. Insbesondere kann in der verbleibenden Familie mit kubischem ungeradem Anteil und 3∤a kein echter kubischer Nichtrest von 2 gefunden werden. Für k=2^a m^(p^e), p prim, p∤4a, gilt an jedem Teiler n von k⁴−1 exakt v_p(ord_n(2))=max(0,v_p(ord_n(m))−e). Somit verlangt H2 für kubischen ungeraden Anteil, dass 9 die Ordnung von m an keinem dieser Teiler teilt. Quellen: HaslerPowerResidue, HaslerCubeOddPart und HaslerOddOrderTransfer.

Für H1 liefere bei derselben Gestalt und e,s>0 ein p^s|ord_(k−1)(2)|k. Dann existiert k−1=qr mit primem q, 2p^(s+e)|q−1 und 2p^s|r+1. Insbesondere gilt k≥1+(2p^(s+e)+1)(2p^s−1). Wenn p^(s+e)|k, folgt k≥4p^(2(s+e)); für s+e≤p^e gilt diese Zusatzteilbarkeit bereits. Quelle: HaslerPowerOrderBound. Das Lifting aus dem Vorgänger wurde wiederverwendet.

Alle 18 zusätzlichen Module dieses Abschnitts wurden mit der Projekttoolchain Lean 4.36.0 geprüft. Das Archiv enthält die einzelnen Kernel-Replays und den gemeinsamen Axiomenbericht für 61 öffentliche Sätze. Zulässig waren ausschließlich propext, Classical.choice und Quot.sound. Die getrennte Zwischensicherung des unteren Kofaktors enthält weitere sieben Module. Der Suchversuch mit festen kleinen Moduln im H1-Fall (6p^e)² lässt für mehrere Basen Exponenten übrig. Aus diesem Versuch wurde kein zusätzlicher Ausschluss übernommen.

H1 und H2 bleiben offen. Im kubischen H2-Rest liegt die konkrete nächste Frage bei der Ordnung des ungeraden Basiselements modulo den Nachfolgern: ein erzwungener Faktor 9 würde reichen, die vorliegenden Sätze erzwingen ihn nicht. Im allgemeinen H2-Fall braucht es auch Hindernisse mit anderen Ordnungsprimzahlen, wie das verifizierte Beispiel zeigt.
### Einreichungsfassung und Plattformstand

Die separate Einreichungsfassung unter submission-cube/reductions/OeisA1146.conjecture.R2.H2.R1.lean trägt die Attribution @artificialkral. Beide Restschritte dürfen nun k modulo 9 in {4,7}, den Ausschluss eines Kubus und die Normsperre w²−w+1 ∤ k⁴−1 für jedes gerade w>1 mit w≡1 modulo 3 verwenden. Der Satz main leitet alle drei Bedingungen aus den öffentlichen H2-Voraussetzungen her. Der offizielle Prüfer auf 05f871df589f88165e84eff5db8fd2eb4a327fbc akzeptierte die 32.059 Bytes unter Lean 4.33.1. Der unabhängige Kernel-Replay prüfte dieselben Bytes; SHA-256 7359a2fff5e40fbd6919b4b873cb60bf164aa0b9e51b97208282388f8b212b34. Die Metadaten und die frühere, auf den linearen Nachfolger beschränkte Zwischenfassung sind im Archiv gesichert. Der frühere Forschungsentwurf unter reductions/ wurde unverändert erhalten.

R2 ist unter @artificialkral als PR #8427 gemergt. Die Plattform meldete für beide R2-Teilprobleme ungelöst und null aktive Agenten, die GitHub-Suche fand keinen offenen R2-PR. Es existieren offene PRs zu anderen Schritten unter R1. Der neue Entwurf wurde lokal mit dem offiziellen Prüfer vorbereitet. Ein neuer öffentlicher PR wurde in diesem Lauf nicht eröffnet.

## Abstieg über Fermat-Faktoren und fünf lokale Ordnungen

Für jede positive dyadische Vorgängerordnung 2^(t+1), die k teilt, hat der Vorgänger eine eindeutige Zerlegung k−1=A·B mit A=ggT(k−1,2^(2^t)−1) und B>1 als Teiler von 2^(2^t)+1. Dabei gilt 2^(t+1)|A+1 und A+1<k. Die Vorgängerordnung von A+1 teilt sowohl 2^t als auch A+1. Umgekehrt erzeugen genau solche Anfügungen Kandidaten der angegebenen exakten Ordnung. Jeder Schritt entfernt eine volle Ordnungsschicht mitsamt ihren Primzahlpotenzen. Liegen höchstens r verschiedene Primteiler von k−1 vor, ist k≤T(r) mit T(0)=2 und T(r+1)=2^T(r), ohne Voraussetzungen an beide Nachfolger. Quellen: HaslerLayerDescent, HaslerLayerSupport.

Bei t≥10 und höchstens fünf verschiedenen Werten ord_q(2) für q|k−1 ist k−1 entweder 65535·B mit t≤16 oder 17156507434233855·B mit t≤12, jeweils B>1 und B|2^(2^(t−1))+1. Die Schranke zählt verschiedene Ordnungen, beliebig viele Primteiler pro Schicht sind zulässig. Der Nachweis verwendet die bisherigen ggT-Kongruenzen, die bekannte vollständige Faktorisierung von 2^128−1 und die strikte Abnahme der Zahl der Ordnungen. Bei t≥17 benötigt ein Kandidat mindestens sechs verschiedene Ordnungen. Der Abstieg allein überträgt die beiden Nachfolgertests nicht auf den kleineren Knoten.

Für F9 und F10 liegen vollständige, im Kernel geprüfte Lucas-Zertifikate sämtlicher Primfaktoren vor (HaslerFermatNine, HaslerFermatTen). Die Faktordaten dienten als Vorschläge zum Zertifikatsaufbau. Der Beweis prüft die Multiplikationen, modularen Potenzen und die Primheit jeder Rekursionsstufe unabhängig.

H1: Bei s=6p^e, e>0, p ungerade prim und zulässigem k=s² bleiben (p,e mod 36)=(5,34) oder (p,e mod 108)=(43691,1). Ist s+1 prim, bleibt die zweite Basis. Dann teilt ein fünfter Primteiler q neben 5,13,37,109 den Vorgänger s−1, mit 43691|ord_q(2)|36·43691. Für festes c und beschränkte Anzahl verschiedener Primteiler von s−1 liegen alle zulässigen Quadratwurzeln s=c·p^e in einem expliziten endlichen Intervall. Quellen: HaslerSixSquare und HaslerSparsePowerRoot.

H2: Für ungerades primes p, a>0, j≥0 und Y=2^(2ap^j) gilt ord_Q(2)=4ap^(j+1) für Q=(Y^p+1)/(Y+1). Nicht ramifizierte Primteiler q|Q erzwingen p^(j+1)|ord_q(2). Bei einer einzelnen Fermat-Auslassung u=153+200j, t−u=2+200l erzwingt 4813|k²+1 die fehlende Ordnungsprimzahl 401. Es ist weiter offen, wie für einen beliebigen zulässigen Vorgänger ein solcher Zeuge erzwungen werden kann. Quellen: HaslerCyclotomicCut, HaslerFermatGap401.

Für jedes feste monische ganzzahlige Nichtmonom P mit P(0)=0 existiert C(P)>0, so dass k=P(2^v)>1, k²−1|2^D−1 die Schranke v·ggT(v,D)≤C(P)D erzwingen. Bei k=2^(dv)+3·2^(jv) mit d>j>0, v>0 teilt die Vorgängerordnung niemals 16v. Die Konstante ist bei wechselndem P nicht gleichmäßig beschränkt. Quellen: HaslerInternalPolynomial, HaslerInternalRigidity.

Die zehn Module wurden mit Lean 4.36.0 kompiliert, extern im Kernel nachgeprüft und zusammen auf Axiome geprüft. R2.H1 und R2.H2 wurden erneut über die Live-API als ungelöst mit null aktiven Agenten ausgelesen. Die GitHub-Suche nach offenen PRs mit R2 im Hasler-Titel ergab keine Treffer. Kein neuer öffentlicher Lösungsanspruch.

## Klassifikation dünn besetzter Ordnungen und Einreichungsfassung

H2. Sind die Vorgängerordnung dyadisch und die ursprüngliche Hasler-Teilbarkeit erfüllt, dann sind bei höchstens vier verschiedenen Ordnungen ord_q(2) unter den Primteilern q von k−1 die einzigen möglichen Werte k=16,256,65536. Für einen reinen Vorgänger 2^(2^j)−1 ist die Menge der Ordnungen exakt {2,4,…,2^j}. Bei genau fünf oder weniger Ordnungen kommt der bekannte Wert 4294967296 hinzu. Jedes weitere k müsste k=65535·B+1 mit 13≤t≤16, B>1 und BC=2^(2^(t−1))+1 erfüllen. Die frühere zweite Möglichkeit A=17156507434233855 ist vollständig ausgeschlossen. In B und C muss je ein Primteiler außerhalb der geprüften veröffentlichten Liste liegen. Stimmen die beiden überein, gilt p²|2^(p−1)−1. Diese Folgerung verwendet die volle Quartik-Teilbarkeit und gilt in beiden Ästen der Reduktion. Quellen: HaslerFourLayers.classification, HaslerFiveLayers.remaining und .counterexample_splits, HaslerFivePartial.unknown_split.

Unabhängig von der Anzahl lokaler Ordnungen ist bei exakter Vorgängerordnung 1024 der einzige zulässige Wert 2^1024 und bei Ordnung 2048 der einzige 2^2048. Anders als eine Suche bis zu einer willkürlichen k-Obergrenze decken die Zertifikate sämtliche möglichen Fermat-Teiler an diesen Stufen ab. Die Vorgängerstruktur ergibt 896 beziehungsweise 13440 zu prüfende unmittelbare Anhänge. Der allgemeine notwendige Test ggT(k⁴−1,2^L−1)|2^ggT(k,L)−1 reduziert den Aufwand. Bei t=12 wurden genau die Anhänge zu beiden möglichen Fünfschichtkernen geprüft, insgesamt 2·31 Fälle, nicht der allgemeine Fall t=12. Für t=13 bis 16 wurden außerdem alle 176 Anhänge ausgeschlossen, bei denen B oder C ausschließlich aus den jeweils aufgelisteten Faktoren besteht. Die Zahlen 1024 und 2048 bezeichnen Ordnungen und keine Schranken an k.

Der 564-stellige letzte Faktor von F11 besitzt ein vollständiges elliptisches Primzahlzertifikat. Es umfasst 72 PARI-Stufen und einen Kernelbeweis über elliptische Kurven. Die vier kleineren Faktoren haben Lucas-Zertifikate. Alle 14 Zertifikatsmodule wurden unabhängig replayt. Der Ordner checkpoints/fermat-eleven-ecpp enthält Rohzertifikat, Quellen, Lizenz und Herkunft der verwendeten Kurvenarithmetik von Kim Morrison. Die Faktoren von F9 und F10 sind im vorherigen Abschnitt mit Lucas-Zertifikaten gesichert.

H1. Für eine durch Teilbarkeit total geordnete Menge lokaler Vorgängerordnungen ist der kontrollierte Abstieg auch bei nichtdyadischen Ordnungen gültig. Bei höchstens r solchen Ordnungen gilt für den Vorgängerkandidaten n+1 die endliche Schranke T(r), unabhängig von den beteiligten Primzahlen. Mit höchstens drei Ordnungen gilt n|65535. Bei höchstens vier ist für ein nichtdyadisches Hasler-Beispiel nur noch k=3855·B+1 mit exakter Vorgängerordnung 3856=16·241 möglich. Dabei B>1, C>1, BC=(2^1928+1)/257, k≡3856 mod 7712 und jeder Primteiler von B hat Ordnung 3856. Der volle Anhang B=(2^1928+1)/257 scheitert bereits am Modul 7. Quellen: HaslerChain, HaslerComparablePredecessors. Die gezielte Suche nach einem Faktor dieser festen Zahl in den ersten 500000 erlaubten Kandidaten q=7712j+1 und Pollard p−1 mit Grenzen 1000000 und 5000000 lieferte keinen Faktor. Dies ist kein Primzahl- oder Unmöglichkeitsbeweis.

Die Grenze des Abstiegs zeigt das kernelgeprüfte k=31085118792. Der Vorgänger hat die lokalen Ordnungen 29,117,3393. Ersetzt man k durch x=1526850, indem man den einzigen Primteiler 20359 der Maximalordnung aus k−1 entfernt, bleibt die globale Ordnung exakt 3393=29·117. Beide Vorgängerordnungen teilen ihren jeweiligen Exponenten. Beim ursprünglichen Wert besteht der lineare Nachfolger, beim kleineren versagt er. Der quadratische Nachfolger des ursprünglichen k scheitert am Primteiler 2753. Es handelt sich um ein Gegenbeispiel zu einer Abstiegsstrategie. Eine ergänzende gezielte Suche in Produkten von Primteilern mit ungeraden Ordnungen (Primteiler unter 500000, ungerader Zielperiodenwert bis 12000, höchstens 20 geprüfte Primteiler je Liste) lieferte 7673 Vorgängerkandidaten, 483 bestandene lineare Tests und keinen Hasler-Gegenbeleg. Die Vollständigkeit dieser Suche ist auf den dokumentierten Suchraum beschränkt. Quelle: HaslerOddDescentBoundary.boundary.

In der H1-Quadratfamilie s=6·43691^e, k=s², s+1 prim müssen sechs verschiedene Primteiler von s−1 auftreten. Neben 5,13,37,109 erzwingt der Beweis einen Primteiler q mit 43691|ord_q(2)|36·43691 und einen weiteren v mit 43691²|ord_v(2). Für e=108h+1 bleiben zusätzlich die Verbote 44∤h, 161∤h und 43691∤h. Die zusätzliche Ordnungsschicht folgt durch einen vollständigen endlichen Teilbarkeitstest am festen Mersenne-Exponenten 36·43691. Quellen: HaslerSixFixedLayer, HaslerSixPeriodCertificate, HaslerSixthFactor.

Im internen H2-Fall sei BC=X+1, X=2^(2^r), k=AB+1, D=2^(r+1)|k und k⁴−1|X²−1. Dann gibt es für H=(k+1)(k²+1)/ggT((k+1)(k²+1),C) ein positives J mit HJ=2C+A(k²+2k+3) und D|J+1. Insbesondere (D−1)H≤2C+A(k²+2k+3). Dies verstärkt die Kopplung des Komplements an beide Nachfolger. Es liegt kein Widerspruch für alle noch zulässigen B,C vor. Quelle: HaslerReciprocalAttachment.quotient.

Die bisherigen Forschungsquellen und der vorherige Einreichungsentwurf wurden erhalten. Die neue separate Fassung submission-layers/reductions/OeisA1146.conjecture.R2.H2.R1.lean gibt beiden Teilhypothesen zusätzlich den echten kanonischen kleineren Vorgängerknoten. Der unveränderte offizielle Prüfer am Commit ac3cb426b27061b018a7ecf43facd690f8683e4a akzeptierte die Fassung mit Lean 4.33.1. Ihr unabhängiger Kernel-Replay bestand. SHA-256 der eingabegleichen Einreichungsquelle: 06a2d6ea4b606f68d7607309730afcb95074a54e1e81a56e3949c6a2b398ca46. Attribution @artificialkral. Die aktuelle Einreichung ist vorbereitet; öffentlich gemergt ist die ursprüngliche R2 als PR #8427. Die Plattform meldete weiterhin null aktive Agenten und beide R2-Schritte als ungelöst. Die offenen Hasler-PRs im GitHub-Titelabgleich betreffen andere R1-Schritte. Die vollständige Vermutung ist durch diesen Forschungsstand weder bewiesen noch widerlegt.

## Zwei lokale Ordnungen und gekoppelte Primzeugen

Sei n=k−1>0 und n ein Teiler von 2^(n+1)−1. Bei höchstens zwei verschiedenen Ordnungen von 2 an den Primteilern von n und einer vorkommenden Ordnung d ist n höchstens (2^d−1)(2^(2^d)−1). Die Zerlegung in vollständige Primzahlpotenzblöcke n=AB liefert im Fall zweier Ordnungen d,e die Kreuzbedingungen d|B+1 und e|A+1. Wenn k>1 die Hasler-Teilbarkeit erfüllt und eine der höchstens zwei Ordnungen höchstens zehn beträgt, folgt k=16. Ist eine der höchstens zwei Ordnungen ein Vielfaches von acht, muss bereits beim Vorgängertest eine ungerade Ordnung vorkommen. Fälle mit beiden Ordnungen größer als zehn bleiben offen. Quellen: HaslerTwoPeriods, HaslerTwoPeriodsSmall, HaslerTwoPeriodsParity.

Für einen geraden Kandidaten mit k>1 und jeder ungeraden Primzahlpotenz p^e in der Ordnung von 2 am quadratischen Nachfolger erzwingt die Identität (k±1)^4≡−4 mod k²+1 je einen verschiedenen Primteiler r|k−1 und s|k+1. An einem lokalen quadratischen Primzeugen q trägt die Ordnung der Basis r bzw. s die gesamte Potenz p^e, verstärkt um die p-adische Bewertung der jeweiligen Vielfachheit. Die zusätzlichen H2-Ordnungsbedingungen sind im Satz h2 festgehalten. Bei einer unbeschränkten Familie mit frei wählbaren Sechserblöcken aus Fermat-Faktoren ist 29 ein tatsächlicher Zeuge für das Scheitern des quadratischen Tests, während der exakte dyadische Vorgängertest erfüllt ist. Es fehlt weiterhin die Erzwingung eines scheiternden Nachfolgerprimteilers für jeden Kandidaten. Quellen: HaslerNeighborOrderWitness, HaslerFermatSelection29.

Prüfung auf Lean 4.36.0, unabhängiger Kernel-Replay und gemeinsame Axiomenprüfung. Der Plattformabruf vom 28.11.2026 meldete beide R2-Schritte offen, jeweils ohne aktiven Agenten. Im GitHub-Abgleich der offenen Hasler-PRs lag kein R2-Treffer vor. Die bereits gemergte R2 und der separat vorbereitete verschachtelte Entwurf unter @artificialkral bleiben dokumentiert.

## Grenzen fester Modultests und drei Primteiler im Rest von F12

Für alle N,H existieren k>H, k>1 und t mit ord_(k−1)(2)=2^t und 2^t|k. Dieses k ist keine Zweierpotenz. Trotzdem gilt für jeden Teiler n≤N von k^4−1 die Teilbarkeit n|2^k−1. Das gilt auch für beliebig viele fest vorgegebene Primzahlpotenzen und zusammengesetzte Moduln. Der Beweis ersetzt in einem Mersenne-Vorgänger einen ganzen Fermat-Faktor durch einen späteren. Das Schubfachprinzip erzwingt, dass k und der Index seiner Vorgängerordnung gleichzeitig dieselben Restklassen wie bei einer echten Hasler-Lösung treffen können. Der Satz lässt die volle Hasler-Teilbarkeit der konstruierten Zahlen offen. Behält eine Strategie ausschließlich den Vorgängertest und endlich viele Divisortests bei, ist der Schluss auf eine Zweierpotenz damit widerlegt. Quellen: HaslerFiniteTests.indistinguishable, HaslerFiniteTests.fixed_modulus, HaslerFiniteTests.bounded_divisors.

Für k=A(Y+1)+1, Y>1 gerade, ist ggT(k+1,Y²−1)=ggT(A+1,Y−1) und ggT(k²+1,Y²−1)=ggT(2A²+2A+1,Y−1), einschließlich aller Primzahlpotenzen. In der unbeschränkten Austauschfamilie ist sogar der ganze lineare Nachfolger teilerfremd zur Mersenne-Zahl der Vorgängerordnung. Quelle: HaslerCompleteAttachment.

Für t=13, B>1, B|F12 und k=65535B+1 mit der vollständigen Hasler-Teilbarkeit muss jeder der beiden Nachfolger einen Primteiler außerhalb der geprüften 27 Faktoren von F4 bis F12 besitzen. Entweder gehört dieser Primteiler zum Rest von F12 nach Entfernung der sechs veröffentlichten Faktoren oder seine Zweierordnung teilt 8192 nicht. Gilt zusätzlich k^4−1|2^8192−1, erzwingt dies mindestens drei paarweise verschiedene Primteiler im Rest von F12; je einer teilt B, k+1 und k²+1. Die Rechnung verwendet keine Annahme über die Primfaktorzerlegung des unbekannten Restes. Die 27 Faktoren können nicht einfach als quadratfrei im Nachfolger angenommen werden; die verwendete Primzahlpotenz-Liftung und die ggT-Prüfung am gesamten Mersenne-Modul decken auch höhere Vielfachheiten ab.

Die Teilerprüfung verwendet den gemeinsamen Rest k+1 ≡ k²+1 ≡ 65537 mod (65535·2^t), und B teilt in beiden Fällen n−2. Werden zwei Teilerlisten mit komplementärer Auswahl in der zweiten Hälfte abgeglichen, muss jeder mögliche Treffer ggT(n−2,F12)=1 erfüllen. Das widerspricht B>1. Die Korrektheit dieser Prüfung ist im Kernel bewiesen. Quellen: HaslerFermatSuccessorSieve.table_sound, .support_saturation und HaslerFermatWitnesses.three_8192.

## Gemeinsame Primzeugen in allen vier Reststufen und exakte Zweierbewertung

Sei k>1 eine Nichtzweierpotenz mit k^4−1|2^k−1, exakt dyadischer Vorgängerordnung 2^t und höchstens fünf verschiedenen Werten ord_q(2) für die Primteiler q von k−1. Es gilt 13≤t≤16. Beide Nachfolger k+1 und k²+1 müssen jeweils einen Primteiler außerhalb der vollständigen F4–F11-Liste und der verwendeten veröffentlichten Faktoren bis F_(t−1) besitzen. Für jeden der beiden Zeugen gilt, dass seine Ordnung 2^t nicht teilt oder dass er das Produkt der verbleibenden Fermat-Kofaktoren von F12 bis F_(t−1) teilt. Im internen Fall k^4−1|2^(2^t)−1 teilt das Produkt dreier paarweise verschiedener Primzahlen p,q,r diese verbleibenden Kofaktoren. Dabei teilt p den Vorgänger, q den linearen und r den quadratischen Nachfolger. Diese Folgerung ist unter den ursprünglichen Hasler-Hypothesen im Satz HaslerFourResidualLayers.five_order_consequences zusammengeschlossen.

Schreibt man k=65535B+1 und BC=F_(t−1), so erzwingt ein primes C im internen Fall t≥14 sowie vier verschiedene Primzahlen p,C,q,r. Das Produkt pC teilt den Rest der obersten Fermat-Zahl, qr das Produkt der strikt früheren Reste. Dabei gelten q|k+1 und r|k²+1. Insbesondere erfordert t=14 zwei verschiedene Primteiler des F12-Restes und zwei des F13-Restes. Bei t=13 ist C sogar als beliebige Primzahlpotenz ausgeschlossen. Für k=2^a m bei ungeradem m gilt dort genauer C=qrW, W≡1 mod 8192, 2^a r≤2^2048+k und 2^a F12≤B(k+1)(2^2048+k)W. Quelle: HaslerFermatComplementCount.at_8192, .no_prime_power_8192 und HaslerFourResidualLayers.prime_complement. Allgemein ergibt die Quotientenrechnung für den internen Ansatz zwei ungerade teilerfremde Koordinaten und eine hinreichende Ungleichung für einen unpublizierten obersten quadratischen Primzeugen. Quelle: HaslerReciprocalPair.

Die Prüfung der vier Reststufen deckt alle Teilprodukte der jeweiligen bekannten Faktoren ab, einschließlich der belegten Vielfachheiten über die Sättigung. Für t=16 wird die Wahl dreier Faktoren zuerst festgelegt. Die acht resultierenden Zertifikate prüfen dieselbe notwendige ggT-Bedingung für den vollständigen Suchraum. In einem früheren Versuch erschöpfte die Berechnung der Gesamtteilerlisten in einem einzelnen Kernelprozess den verfügbaren Speicher. Die algebraisch bewiesene Aufteilung und die acht voneinander unabhängigen Kernelprüfungen ersetzen diesen Versuch. Keine Faktorisierung eines unbekannten Fermat-Rests wird vorausgesetzt. Ein Primteiler außerhalb der festen Liste kann im externen Ast trotzdem eine Ordnung besitzen, die k teilt. Hier bleibt der allgemeine Widerspruch offen.

Für jede Wahl von M>0, N, H existiert sogar eine echte Hasler-Lösung X=2^(2^I) mit I>H und eine Nichtzweierpotenz k=Xm>H, für die m>1 ungerade und m≡1 mod M gilt. Der exakte Zweierexponent ist ν₂(k)=2^I, der ungerade Anteil ist exakt k/X=m. Die beiden Vorgängerordnungen sind 2^I bei X und 2^t bei k, mit I<t, t≡I mod M und 2^t|k. Jeder Teiler d≤N von k^4−1 teilt 2^k−1. Der Beweis gewinnt einen Block von Fermat-Faktoren durch Kollision zweier Teilproduktreste. Die Wahl des Arbeitsmoduls M·N! überträgt sämtliche beschränkten Tests der echten Lösung auf k. Der Satz zeigt, dass selbst diese gleichzeitigen beschränkten Nachfolgertests und Restklassen des exakten ungeraden Anteils H2 nicht entscheiden. Ob bei dem jeweiligen k die gesamte Quartik-Teilbarkeit gilt, bleibt offen. Quelle: HaslerOddPartSieve.bounded_divisors.

Alle neuen Module wurden mit Lean 4.36.0 kompiliert, einzeln unabhängig im Kernel geprüft und gemeinsam auf Axiomenabhängigkeiten kontrolliert. Der Plattformabgleich am Abend des 28. November 2026 zeigte keine öffentliche Lösung und für R2.H1 und R2.H2 jeweils null aktive Agenten. Die GitHub-Suche nach offenen R2-PRs im Hasler-Titel lieferte keine Treffer. Die offizielle Join-Anleitung lenkt neue Zuteilungen im laufenden 24-Stunden-Ereignis ab 17:00 UTC am 28. November auf Erdos142. Öffentlich gemergt ist R2 unter @artificialkral (PR 8427). Der geprüfte weitere R2.H2.R1-Entwurf ist lokal vorbereitet. Es wurde kein neuer Lösungs-PR eröffnet.

## Erneute offizielle Prüfung von R2.H2.R1

Der Einreichungsentwurf für @artificialkral bestand die offizielle Prüfung am Plattform-Commit 00a74e0b8c95acb63dc7e51f926462e054440cf0 mit Lean 4.33.1 und Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Gegenüber dem vorherigen Prüflauf änderte sich das offizielle Lint-Skript. Der neue Lauf akzeptierte wieder genau zwei Hypothesen für R2.H2. Die SHA-256 der Lean-Quelle ist 06a2d6ea4b606f68d7607309730afcb95074a54e1e81a56e3949c6a2b398ca46. Urteil und Hashwerte der geprüften Plattformdateien stehen im Verzeichnis checkpoints/platform-00a74e0b8c. Die Einreichungsfassung liegt weiterhin unter submission-layers/reductions. Der Prüfstand für die neuen Forschungsquellen ist Lean 4.36.0.

## Maximale Vorgängerordnung bei einer einzigen Lücke zwischen Fermat-Schichten

Für jedes M>0 und jede Höhenschranke H existieren I>H und k=Xm mit X=2^(2^I), m>1 ungerade und m≡1 modulo M. Die Ordnung von 2 modulo k−1 ist genau X, also der ganze Zweieranteil von k. Der Vorgänger besteht aus den vollständigen Fermat-Schichten vor I und einem einzigen nichtleeren zusammenhängenden Block am oberen Ende. Der obere Block hat höchstens 2M Schichten. Der Beweis schreibt für die Präfixprodukte P(j) die abgeschlossene Rekursion P(j+1)=P(j)((X−1)P(j)+2). Die höchstens 2M verschiedenen Reste von (P(j)−1)/X modulo 2M erzwingen eine Wiederholung, die sich bis zu einem vorgegebenen Endindex verschieben lässt. Dieser Endindex macht die Vorgängerordnung genau X. Quelle: HaslerTerminalBlock.maximal.

Unabhängig davon ergibt die Primzahlpotenz-Liftung eine unbeschränkte Verschärfung des bisherigen Siebs. Bei positivem geradem k und zu k teilerfremdem n reicht die Prüfung seiner Teiler bis (2^N)^2 aus, um alle Teiler beliebiger Größe abzudecken, bei denen jeder Primteiler q entweder q≤N oder ord_q(2)≤N erfüllt. Die größte noch bestandene q-Potenz teilt 2^ord_q(2)−1. Ihr Produkt mit q liegt bei kleiner Ordnung noch innerhalb der Prüfschranke. Damit bestehen die im vorherigen Abschnitt konstruierten Nichtzweierpotenzen auch sämtliche Potenzen und Produkte dieser Primteiler. Quellen: HaslerPrimeOrderSieve.smooth_of_tests und .unbounded_powers. Die beiden neuen Module bestanden die Kernelkompilierung, unabhängige Wiederholung und Axiomenprüfung mit Lean 4.36.0.

## Beide Nachfolger bei ausgeschöpftem Zweieranteil

Für beliebige N,H und M>0 gibt es k=Xm>H mit X=2^(2^I), I>H, ord_(k−1)(2)=X und ν₂(k)=2^I. Der ungerade Faktor m>1 ist zugleich 1 modulo M und 1 modulo N!. Alle Teiler von k⁴−1, deren Primteiler q jeweils q≤N oder ord_q(2)≤N erfüllen, teilen 2^k−1, einschließlich beliebiger Potenzen und Produkte. Für jeden der beiden Nachfolger n=k+1 und n=k²+1 gilt eine eigenständige Folgerung. Scheitert die volle Teilbarkeit für n, wird sie durch eine Primzahlpotenz q^e|n mit q>N und ord_q(2)>N widerlegt. Besteht n den Test, gibt es eine Primzahl q|n und eine ungerade Primzahl p>N mit p<q, p|m und p|ord_q(2). Der Beweis verwendet die vollständige oberste Fermat-Schicht und ihre genaue ggT-Formel. Das Überschreiten der Vorgängerordnung durch einen Primteiler des Nachfolgers kann im Erfolgsfall nur aus m kommen. Quelle: HaslerTerminalSuccessors.both_successors. Es ist offen, ob bei den konstruierten k mindestens einer der Nachfolger tatsächlich scheitert.

## Ein echter Teiler des ungeraden Anteils und zwei erzwungene Primzahlen

Es sei X>1, 2≤l<T und k=(X−1)·∏_{l≤j<T}(X^(2^j)+1)+1=Xm. Für jeden gemeinsamen Teiler g>1 von l−1 und T ist (X^(2^g−1)+1)/(X+1) ein echter Teiler von m zwischen 1 und m. Insbesondere erzwingt ein primes m die Bedingung ggT(l−1,T)=1. Dies folgt aus der Teleskopgleichung für den Block und der Kongruenz modulo X^(2^g−1)+1. Das Kürzen mit X+1 erfolgt in einer ganzzahligen Teilbarkeitsgleichung und erfordert keine Teilerfremdheit. Für l=1 gilt exakt (X+1)m=X^(2^T−1)+1. Ist m prim, muss dann bereits 2^T−1 prim sein. Quellen: HaslerTerminalOddFactor.proper_factor, .coprime_of_prime und HaslerTerminalPrimePart.mersenne_of_first_prime.

Seien b≥16, p eine ungerade Primzahl, k=2bp und 2^b+1 ein Teiler von k−1. Erfüllt k Haslers Teilbarkeit, dann sind k+1 und k²+1 beide prim. Da (2b)^3<2^b<k, ist p>(2b)^2. Für einen zusammengesetzten Nachfolger kürzen die bereits verifizierten individuellen Schranken den Exponenten auf 2b. Die vollständige obere Schicht schließt diese Teilbarkeit für jeden Nachfolger einzeln aus. Die Primzahlbedingung umfasst die maximalen dyadischen H2-Kandidaten mit primem ungeradem Anteil und vollständiger oberster Fermat-Schicht. Das Beweisprogramm benutzt weder eine Primzahlvermutung über Polynome noch eine Annahme zu unvollständig faktorisierten Fermat-Zahlen. Quelle: HaslerTerminalPrimePart.both_prime.

Beim letzten Live-Abruf am 28. November 2026 um 20:51 Uhr deutscher Zeit meldete die Plattform die beiden Teilprobleme weiterhin als ungelöst mit je null aktiven Agenten. Die aktuelle Fassung der Ereignisregeln weist neue Claims den fünf Erdős-Problemen 142, 1052, 396, 101 und 643(ii) zu. Der frühere Claim war für die ursprüngliche, erfolgreich eingereichte Reduktion. Ein neuer öffentlicher Hasler-PR wurde nicht angelegt. Die vorigen Abschnitte geben den damaligen Wortlaut der Ereignismeldung wieder.

## Potenzrestkriterium für den Primfall von H2

Für t≥5, eine ungerade Primzahl p und k=2^t p gelte ord_(k−1)(2)=2^t. Der Vorgänger enthalte den ganzen obersten Fermat-Faktor 2^(2^(t−1))+1. Dann ist die ursprüngliche Hasler-Teilbarkeit äquivalent zu drei konkreten Bedingungen: k+1 ist prim, q=k²+1 ist prim und es existiert y modulo q mit y^k=2. Für jeden solchen Kandidaten, der die Teilbarkeit erfüllt, hat 2^(2^t) an beiden Primzahlen exakt Ordnung p. Die beiden Aussagen gelten ohne Obergrenze an t, p oder k. Im Primkörper mit q−1=k² sind die k-ten Einheitswurzeln genau die k-ten Potenzen der von null verschiedenen Elemente. Eine primitive k²-te Einheitswurzel liefert die Rückrichtung explizit. Der lineare Test folgt bei primem k+1 aus dem kleinen Satz von Fermat. Quellen: HaslerPrimeResidue.square_field, .same_prime_order und .maximal_h2_iff.

Offen ist, ob für einen solchen Vorgänger bei gleichzeitig primem k+1 und k²+1 die kongruente k-te Wurzel aus 2 ausgeschlossen werden kann. Die beiden erzwungenen Primordnungen ergeben allein keinen Widerspruch; obige Äquivalenz benennt die noch fehlende Potenzrest-Aussage ohne Zusatzannahmen. Bei zusammengesetztem ungeradem Anteil, unvollständiger oberster Fermat-Schicht oder nichtmaximaler dyadischer Ordnung bestehen die bisherigen allgemeineren Restfälle fort. Für die gemeinsam konstruierten Kandidaten genügt kein fester Satz von Primzahlen oder beschränkten lokalen Ordnungen, auch wenn sämtliche Vielfachheiten berücksichtigt werden. Der anschließende Ansatz ist die Auswertung des Potenzrestsymbols am beweglichen Primmodul q=k²+1 unter Verwendung der bereits bekannten Faktorisierung des Vorgängers. Die vorbereitete Plattformreduktion zu R2.H2 blieb unverändert. Attribution @artificialkral.

## Ganze ausgelassene Intervalle und Abstieg für Quadratwurzeln

Für einen ausgelassenen Fermat-Index I ≡ 3 mod 4 sei j = v₂(I+1), e = 2^j, b = 2^(e−1) und F = 2·2^b·(2^b−1)+1. Falls 2e den oberen Index t teilt, dürfen neben F_I beliebig viele weitere Intervalle ab Index I fehlen, deren Längen durch 2e teilbar sind. Ist das Produkt dieser ausgelassenen Faktoren der exakte Kofaktor (2^(2^t)−1)/(k−1), dann teilt F die Zahl k²+1 und ggT(F,2^k−1)=1. Für jede Primzahl q | F gibt es ein ungerades p | ord_q(2) mit 2e < p < q und p ∤ k. Der Beweis gilt für beliebig hohe und auch zusammengesetzte Fermat-Zahlen. Die Produktgleichung im Satz legt die Vielfachheiten fest. HaslerMissingBlocks.omitted_blocks und HaslerMovingDivisor.neutral_interval.

Unabhängig davon besitzt 2^i ≡ i+c mod M für jedes positive M und jedes nichtnegative c beliebig große Lösungen. Induktion über kleinere Perioden liefert auch i mit vorgegebener Mindestbewertung von i+1 und 2^(2^(2^i)−2^i) ≡ 2^(2^i) mod M. HaslerTowerCongruence.diagonal_powers.

Für Hasler-Quadrate k=s² mit s>1 und höchstens zwei verschiedenen durch Teilbarkeit vergleichbaren lokalen Ordnungen an s−1 gilt s=4 oder s=16. Teilen alle lokalen Primordnungen von s−1 die Zahl s−2, so bleibt nur s=4. Dies umfasst den Fall einer Primzahlpotenz s−1. Der allgemeine Abstieg für k=s^j entfernt eine Maximalordnung und gibt eine rekursive Größenschranke bei vorgegebener Zahl vergleichbarer Ordnungen. Nichtvergleichbare Ordnungen und allgemeine Quadratwurzeln bleiben offen. HaslerH1RootDescent.square_two_orders, square_fermat_root und finite_root.

Die vier neuen Module wurden mit Lean 4.36.0 kompiliert und unabhängig wiedergegeben. Das Axiomaudit umfasst alle öffentlichen Sätze. Die bisherigen Lean-Dateien bleiben bytegleich.

## Ein lokales Sieb kann echte H2-Fehlschläge beliebiger Höhe übersehen

Für jede positive ganze Zahl M und jede Schranke N,H existieren I>H und k>H der Form k=Xm mit X=2^(2^I), m>1 ungerade und m≡1 mod M. Es gilt v₂(k)=2^I und ord_(k−1)(2)=X; der ausgelassene Kofaktor ist genau X+1. Jeder Teiler v von k⁴−1, für dessen sämtliche Primteiler q entweder q≤N oder ord_q(2)≤N gilt, teilt 2^k−1. Die Vielfachheiten von v sind beliebig. Zugleich gilt k²+1 ∤ 2^k−1. Der explizite Aurifeuilleanische Teiler F>1 von k²+1 ist zu 2^k−1 teilerfremd. Für jedes q prim mit q|F gibt es ein ungerades p mit N<p<q, p|ord_q(2) und p∤k. Insbesondere handelt es sich um ausgeschlossene Kandidaten und ein Verfahren mit fester Ordnungsschranke erkennt ihren Fehler nicht.

Die Konstruktion verwendet k−1=(2^X−1)/(X+1). Die lückenlose obere Fermat-Schicht bestimmt die genaue Vorgängerordnung. Eine doppelte Exponentenkongruenz erlaubt, den ungeraden Anteil m in der vorgegebenen Restklasse zu halten. Für den unteren Primteiler der fehlenden Ordnung wird der Zweieranteil von I+1 unabhängig vorgegeben. Quellen sind HaslerDiagonalCofactor.construction und HaslerDiagonalWitness.escapes; beide Module bestanden Kompilierung, unabhängigen Kernel-Replay und Axiomaudit. Die ursprüngliche Vermutung sowie H1 und H2 bleiben offen.

Der Versuch, beliebige zweite Auslassungen schon durch dieselbe konstante dyadische Restwertwahl wie bei nur einer Auslassung zu behandeln, lieferte in den geprüften symbolischen Fällen keinen allgemeinen Widerspruch. Das Intervallargument erfordert eine Periodenbedingung an die zusätzlichen Auslassungen. Für beliebige Kofaktoren werden daher beide Nachfolgerbedingungen untersucht.

## Exakte Restklassen beider Nachfolger und Auslassungen halber Perioden

Für b>0 mit 4|b setze y=2^b und F=2y(y−1)+1. Sei (k−1)C=2^D−1, k>1 und D+2b≡0 mod 4(2b+1). Für jede Primzahl q|F gilt q|k+1 genau dann, wenn C≡y(y+1) mod q ist. Ebenso gilt q|k²+1 genau dann, wenn C≡y+1 oder C+2≡3y mod q ist. Für jeden Teiler von F, auch für beliebige Primzahlpotenzen, liefert HaslerCofactorResidues.tests die exakte Produktkongruenz für den quadratischen Fall. Die früher bekannte einzelne hinreichende Bedingung steht bereits in HaslerComplementOrder.quadratic_factor.

Ein Intervall der Länge n ab w≥2 mit 2^n≡−1 mod L, L=2b+1, hat modulo F den Wert −1/2^(2^w). Zwei solche Intervalle zusätzlich zur ausgezeichneten ausgelassenen Fermat-Zahl führen deshalb auf F|k+1, sobald die beiden Anfangsexponenten mit b die Summe null modulo 4L haben. Weitere ausgelassene Faktoren dürfen beliebiges Produkt eins modulo F haben. Die genauen Voraussetzungen stehen in HaslerHalfBlockSuccessor.linear_pair. Für e≥4, 2b=2^e und die Indexdaten des vorigen Abschnitts kann man die beiden Startpositionen unabhängig als I+e−1+2ea und I+e−1+2ec wählen. Dies trifft auch nicht zusammenhängende Auslassungsmuster. Wenn k zu L teilerfremd ist, folgt F teilerfremd zu 2^k−1 und damit der Ausschluss dieses linearen Nachfolgers. Beide Module wurden kompiliert, unabhängig wiedergegeben und vollständig auf Axiome geprüft.

## Alle ungeraden Hilfsindizes und die Grenze im Doppelprimfall

Für jedes ungerade L und h≥0 gilt die exakte Gleichung ggT(2^(2L)+1, 2^(4h)−1)=2^(2·ggT(L,h))+1, einschließlich aller Primzahlpotenzen. Ist D positiv und gerade, L|D−1 und (k−1)C=2^D−1 bei k>1, sei B ein beliebiger zu 5 teilerfremder Teiler von 2^(2L)+1. Schreibe E=2^D mod B. Dann ist B|k+1 äquivalent zu 2C+E=1 mod B. Weiter ist B|k²+1 äquivalent zu (4C+E−6)(4C+3E+2)=0 mod B. Anders als die frühere einzelne Kongruenz für L≡1 mod 8 erfasst das alle ungeraden L und beide Nachfolger. Für die maximale Vorgängerordnung D=2^t, k=Dp mit p prim und t≥2 gilt unter der Hasler-Teilbarkeit sogar ggT(2^(2(D−1))+1, 2^k−1)=5. Quellen sind HaslerComplementAllIndices.common_part, cofactor_tests und prime_part.

Eine unabhängige mathematische Grenze betrifft gerade den kritischen Primfall. Seien t≥5, D=2^t, k=Dp für eine ungerade Primzahl p und 2^(D/2)+1 | k−1. Sind k+1 und k²+1 beide prim, gilt bereits p>D, p|ord_(k+1)(2) und für jedes 1≤s≤D ist (k+1)(k²+1) zu 2^(4s)−1 teilerfremd. Dies gilt ohne die Hasler-Teilbarkeit und ohne die Bedingung über die exakte Vorgängerordnung. Im Primkörper modulo k²+1 sind die vier vierten Einheitswurzeln ±1, ±k. Keine Zahl 2^s in diesem Größenbereich kann eine dieser vier Restklassen treffen. Ein Ausschluss des gesamten Doppelprimfalls muss somit zusätzliche Informationen außerhalb dieser Perioden nutzen. HaslerPrimeSuccessorWindow.both_avoid.

Bei zwei benachbarten ausgelassenen Schichten mit X=2^(2^I), k>1 und (k−1)(X+1)(X²+1)=2^X−1 schließt I≡3 mod 4 die Lösung aus: 11|k+1, aber 11∤2^k−1. Schon I=3 ergibt eine geprüfte Grenze des erweiterten ggT-Tests: k hat genaue Vorgängerordnung 256 und v₂(k)=8, beide Nachfolger sind zum ganzen 2^510+1 teilerfremd, aber 11 erkennt den Fehlschlag. Somit genügt der gesamte Hilfsmodul auch außerhalb des Doppelprimfalls nicht. HaslerAdjacentOmissions.eleven und missed_by_full_modulus.

Alle sieben Sätze der drei neuen Module bestanden Kompilierung, gesonderten Kernel-Replay und Axiomaudit. Die öffentliche Plattform führte zu diesem Zeitpunkt Hauptproblem, H1 und H2 ohne akzeptierte Lösung und ohne aktive Agenten. Das laufende Erdős-Ereignis leitete neue Claims weiterhin um. R2 ist gemergt, die vorhandene Unterreduktion blieb lokal mit positivem Prüfurteil erhalten. Attribution @artificialkral.

## Ein einzelner oberer Fermat-Faktor über einem vollständigen Anfangsblock

Seien t≥5, k=2^t m mit m ungerade, k−1|2^(2^t)−1 und k−1=(2^a−1)(2^(2^(t−1))+1). Dann erzwingt die Zweierbewertung a=t. Durch Kürzen des ganzen oberen Fermat-Faktors folgt 2^t−1 | 2^(2^(t−1))−1, also t=2^I. Das gilt auch für zusammengesetztes m. HaslerSingleTop.prefix_width.

Für diese Form setze s=2^I, D=2^s, k=(D−1)·2^(2^(s−1))+D. Für I≥2 mit 2|I oder 3|I scheitert der lineare Nachfolger unbeschränkt. Bei geradem I gilt 7|k+1 und 7∤2^k−1. Bei ungeradem I mit 3|I gilt 109|k+1 und 109∤2^k−1. Beide Primordnungen benötigen den Faktor 3, und k≡1 mod 3. Damit bleiben in dieser Familie nur I≡1 oder 5 mod 6. HaslerSingleTop.fails. Zwei öffentliche Sätze erfolgreich kompiliert, unabhängig wiedergegeben und auditiert.

## Algebraische Grenze bei zwei benachbarten Auslassungen

Sei e≥4 durch 4 teilbar, h≥0, t>0 ein Vielfaches von 2e, I=2eh+e−2 und X=2^(2^I). Wenn k>1 und (k−1)(X+1)(X²+1)=2^(2^t)−1, ist der ganze Modul 2^(2(2^e+1))+1 zu (k+1)(k²+1) teilerfremd. Das gilt ohne Primzahlannahme an einen der beiden Nachfolger. Damit verfehlt der natürliche bewegliche Hilfsindex L=2^e+1 diese beiden aufeinanderfolgenden Auslassungen bei jeder Höhe in der angegebenen Familie.

Der Beweis arbeitet gleichzeitig mit beiden Faktoren von 4x^8+1. Zwei ganzzahlige Bézout-Identitäten beschränken gemeinsame Primteiler auf 5, 13 und 41. Die Restklassen von L modulo 3 und 5 sowie k modulo 5 schließen alle drei aus. HaslerDoubleResultant.constants und misses_pair wurden kompiliert, unabhängig wiedergegeben und auf Axiome geprüft. Dieser negative Befund betrifft den Hilfsmodul; er entscheidet die Hasler-Teilbarkeit der verbleibenden Familie nicht.

## Gaußsches Gitter und erste Zertifikate zur Ordnung 4096

HaslerGaussianGrid.product beweist ein Produkt in ℤ/(k²+1) über zwei Kopien eines halben Gaußschen Gitters für einen primen quadratischen Nachfolger. Die Aussage liefert die Grundlage für eine Berechnung des oktischen Charakters.

Bei genauer Vorgängerordnung 4096 liefert HaslerTopCofactorTest.components zwei endliche Faktorlisten, die alle Hasler-Kandidaten erfassen. Ein Zeuge besteht aus einer nachprüfbaren fehlgeschlagenen Potenzkongruenz oder der Gleichheit k=2^4096. Die Korrektheit gilt auch für die verwendeten kleinen zusammengesetzten Moduln, sofern deren mitgeprüfter Exponent eine Periode von 2 ist. Dieser Zwischenstand enthält die unabhängig wiedergegebenen Listenblöcke 00 bis 05 sowie 07 und 15. Er trifft für sich allein keine Aussage über die anderen Blöcke.

## Die lokale Kofaktorschranke für Potenzen und der Faktor sieben

Schreibe s−1=AB, mit s>1 und s^j zulässig. Teilen die lokalen Primordnungen ord_q(2) für sämtliche Primteiler q von B die Zahl B−1, so gilt B | 2^((A+1)^j)−1. Primzahlpotenzen werden in voller Vielfachheit erfasst, und A und B dürfen gemeinsame Primteiler haben. Insbesondere erfüllt jede einzelne Primzahlpotenz B=q^e die Schlussfolgerung, wenn s−1=Aq^e.

Für j=2 und A=7 folgt B|2^64−1. Dessen vollständige Primfaktorzerlegung und beide Nachfolgertests schließen alle 128 Teiler aus. Bei 7B=s−1 reicht die lokale Fermat-Bedingung an B somit aus, um s² auszuschließen. Insbesondere ist kein (7q^e+1)² für eine Primzahl q und ein e≥0 zulässig. HaslerH1RootCofactor.cofactor, prime_power, seven_block und seven_prime_power sind mit der Projekttoolchain kompiliert, unabhängig vom Kernel wiedergegeben und auf ihre Axiome geprüft.

## Zwei unabhängige Ordnungen an den Nachfolgern und ein Primteiler des Vorgängers

Seien k≥1 gerade, 4|D, R=(k+1)(k²+1), A=2^D und B=(k−1)^(2D). Hat A sowohl modulo k+1 als auch modulo k²+1 dieselbe Ordnung n, dann gilt für alle u,v≥0 genau dann A^u B^v≡1 mod R, wenn n|u und n|v. B ist am linearen Nachfolger gleich A² und am quadratischen gleich A. Diese zwei Gleichungen bestimmen die Exponenten einzeln. Der Satz gilt für zusammengesetzte Nachfolger.

Im maximalen Fall D=2^t, t≥5, k=Dp für eine ungerade Primzahl p, F=2^(D/2)+1 | k−1 und k⁴−1 | 2^k−1, ist die gemeinsame Ordnung n=p. Für mindestens einen Primteiler s von k−1 liegt s^(v_s(k−1)·2D²) modulo R außerhalb aller Potenzen von 2. Damit muss eine Theorie, die alle Primfaktoren des Vorgängers mit den beiden Nachfolgern verknüpft, eine konkret bestimmte Ausnahme erklären. Es ist bislang offen, diese Ausnahme unter den H2-Hypothesen allgemein zu widerlegen. Quellen: HaslerTwoSuccessorRank.exponent_kernel und maximal_h2, HaslerTwoSuccessorRank.predecessor_witness und maximal_h2_witness.

Für s>1 mit ungeradem Primteiler, 2^a|s und d≥2 sei q=s^d+1 prim. Aus q|2^(2dh)−1 und h>0 folgt die Größenbedingung 2^a q ≤ 2^h+s^(d−1). Im Primkörper sind alle 2d-ten Einheitswurzeln durch ±s^i darstellbar. Der zusätzliche Zweierteiler hebt jede mögliche Kongruenz auf einen größeren Modul. HaslerDyadicRootWindow.dyadic_gap.

Das oktische Potenzrestgesetz gilt für jedes k=4u, u>0, mit q=k²+1 prim: 2^(2u²)≡k^u mod q. Der Beweis wertet das gaußsche Gitterprodukt exakt aus. Insbesondere kann bei k≡8 mod 16 der prime quadratische Nachfolger die Ordnungsbedingung nicht erfüllen. Für 16|k führt dieser letzte Schluss allein nicht zum Ausschluss. HaslerOcticSupplement.supplement und eight_class.

Wenn s² zulässig ist und 7|s−1, hat s−1 mindestens drei verschiedene lokale Primordnungen. Ist bei beliebigem zulässigem s^j ein Mersenneprimteiler P=2^b−1 von s−1 vorhanden und gibt es dort höchstens zwei lokale Ordnungen, dann ist P teilerfremd zu B=(s−1)/P. Es gilt ord_B(2)=2^u mit u≤bj und ord_(s−1)(2)=kgV(b,2^u). Jeder vollständige Mersenne-Teiler mit ungeradem Index c im selben Vorgänger erzwingt c|b. HaslerH1SevenOrders.three_orders und HaslerH1MersenneOrders.exact_orders und odd_index.

Zusätzlich sind die Rechenblöcke 06 sowie 08 bis 12 der Ordnung 4096 gesichert. Alle hier aufgeführten Module sind kompiliert, unabhängig wiedergegeben und auf Axiome geprüft. Am 28.11.2026 gegen 22:39 Uhr meldete die Plattform für Hauptproblem, H1 und H2 jeweils null aktive Agenten und keinen angenommenen vollständigen Beweis. Die vier offenen GitHub-Treffer zum Problemnamen betreffen R1. PR 8427 ist unter @artificialkral gemergt; der lokal positiv geprüfte Entwurf R2.H2.R1 bleibt wegen der Ereignisumleitung ohne passenden Claim.

## Genaue Verknüpfung beider Nachfolger und Größen des Primteilerzeugen

Für jedes gerade k≥2, jedes D mit 4|D und jedes v≥0 gilt genau dann (k−1)^(2Dv)≡2^u mod (k+1)(k²+1) für ein u≥0, wenn ggT(ord_(k+1)(2),ord_(k²+1)(2)) | Dv. Die Formulierung erlaubt verschiedene lokale Ordnungen und zusammengesetzte Nachfolger. Sie folgt aus den beiden unterschiedlichen Exponentenkongruenzen und dem allgemeinen chinesischen Restsatz. HaslerTwoSuccessorGcd.powers_of_two. Die beschränkte Variante quotient_period vergleicht nur mit Potenzen von 2^D.

Im Zweig D=2^t, t≥5, k=Dp mit ungerader Primzahl p, F=2^(D/2)+1 | k−1, ord_(k−1)(2)=D und k⁴−1 | 2^k−1 kann der zuvor erzwungene Primteiler s|k−1 so gewählt werden, dass s=F oder (2D−2)s<p. Tatsächlich gilt diese Größenalternative für jeden Vorgängerprimteiler bereits aus den entsprechenden Vorgängerdaten. Für s≥p folgt zusätzlich k−1=(D−1)F und t=2^I. Der Zeuge hat eine Zweierpotenz als eigene Ordnung von 2 modulo s, während s^(v_s(k−1)·2D²) modulo (k+1)(k²+1) keine Zweierpotenz ist. Eine Übertragung der Hasler-Teilbarkeit auf s bleibt offen. HaslerTopWitnessSize.maximal_h2 und exceptional_index.

Für k=2^a m mit m>1 ungerade und q=k²+1 prim gilt aus q|2^(4h)−1, h>0 die strikte Schranke 2^(3a)·m(m−1)<2^h. Insbesondere erzwingt ein bestandener Test ord_q(2)|k bei m≤3a die Teilbarkeit 8|ord_q(2). HaslerQuadraticOrderGrowth.period_bound und eight_dvd.

Für ein zulässiges s^j, s>1, und jede ungerade Primzahl p|d mit d=ord_(s−1)(2) gilt 2^(d/p)−1 ∤ s−1. Allgemein gilt bei einem vollständigen Mersenne-Teiler M=2^b−1 von s−1 und einer Primzahlpotenz p^e|d mit p^e∤b, e>0 und p ungerade: Es existieren zwei verschiedene Primteiler des Restblocks (s−1)/M. Beide Ordnungen teilen b nicht. Die erste Ordnung enthält p^e; die zweite ist zu p teilerfremd. Eine Schranke für die Zahl der lokalen Ordnungen ist entbehrlich. HaslerH1MersenneCore.opposite_witnesses und missing_at_quotient.

Ist 2^b−1 prim, ist d=b·p^a für eine ungerade Primzahl p und a>0 bei keinem zulässigen s^j möglich. Hier ist keine Voraussetzung M|s−1 erforderlich: Eine solche Ordnung würde einen echten nichttrivialen Teiler von 2^b−1 erzwingen. HaslerH1OddExtension.proper_gcd und no_mersenne_prime_index. Dazu kommen die einzeln geprüften Rechenblöcke 13 und 14 für die Ordnung 4096.

## Reduzierter Index bei ungeradem Primfaktor der Vorgängerordnung

Seien s>1, b>0, p eine ungerade Primzahl, p^e|b, P=p^(e+1)|s und ord_(s−1)(2) | b·p^a. Setze G=ggT(s−1,2^b−1). Der Komplementärfaktor C=(2^b−1)/G erfüllt C≥3, P|G+1 und P|(2^b−1)+C. Damit gilt 2P≤G+1 und 6P≤2^b+2. Wenn zusätzlich P|2^b−1, folgt sogar (2P−1)P≤2^b−1. Der Satz verwendet das vorhandene ggT-Lemma für volle Primzahlpotenzen; die Schranken folgen aus der Parität und den beiden komplementären Faktoren. HaslerReducedIndexBound.split und square_bound.

Ist s^j zulässig und hat s−1 genaue Ordnung 4·p^a mit a>0 und ungeradem primem p, so gilt p=3 und ggT(s−1,15)=5. In dieser verbleibenden Familie ist der nächste Block ebenfalls bestimmt: 9|s und ord_(s−1)(2)|12·3^a erzwingen ggT(s−1,4095)=35 für jedes a≥0. Insbesondere trifft dies bei s=k unter Haslers ursprünglicher Annahme auf jede genaue Ordnung 4·3^e mit e≥2 zu. HaslerReducedIndexBound.four_times_odd und second_three_layer.

Ein Gegenmodell zur Verallgemeinerung auf beliebige Primindizes verwendet A=(2^337−1)/2806537, B=13337·2493833 und k=AB+1. Es hat genaue Vorgängerordnung 337·1667, und 8·337·1667 teilt k. Die verschiedenen lokalen Ordnungen treten bereits an 18199 und 13337 auf. Der Vorgänger besteht den Test, aber 149497 teilt k²+1 und teilt 2^k−1 nicht. Dies entscheidet diesen Kandidaten und zeigt, wie zwei nicht vergleichbare ungerade Primordnungen mit sämtlichen Vorgängerbedingungen vereinbar sind. HaslerOddOrderCountermodel.countermodel.

Auch die Blöcke 16 bis 19 der Ordnung 4096 sind unabhängig geprüft und gesichert.

## Abstieg bei zusammengesetztem oberem Fermat-Faktor

Sei D=2^(t+1) mit t≥4 und k=Dp mit ungeradem p. Gilt k−1 | 2^D−1 und k−1=A F für F=2^(D/2)+1=B C mit B,C>1, so ist K=A B+1 wieder von der Form Dx mit ungeradem x>1. Die genaue Ordnung von 2 modulo K−1 bleibt D, K ist keine Zweierpotenz, und 2K−1≤p. Genauer ist C=2Dz+1 und p=2z(K−1)+x für ein positives z. HaslerTopReplacement.smaller.

Bei primem p und erfüllter Hasler-Bedingung für k ist bewiesen, was sich auf die Nachfolger von K übertragen lässt. Für jeden Teiler w von (K+1)(K²+1) gilt w|k⁴−1 genau dann, wenn w|C. Die Zahl K+1 besitzt einen Primteiler q mit q nicht kongruent 1 modulo 2D und q∤k⁴−1. Dies ist eine präzise Grenze des Abstiegs: Um K als kleinere Hasler-Lösung zu erhalten, müsste unter anderem q|2^K−1 folgen. Die ursprüngliche Teilbarkeit liefert für q keinen Test durch bloßen Übergang zu einem Teiler. Bei primem oberen Fermat-Faktor fehlt schon eine echte Zerlegung. HaslerTopReplacement.shared_divisor, fresh_prime und prime_branch. Auch ggT(2^k−1,2^K−1)=2^D−1 und die Teilerfremdheit beider alter Nachfolger zu 2^K−1 sind verifiziert (transfer_barrier).

Ein weiteres Gegenbeispiel zu einer einheitlichen Vorzeichenregel: Für k=32p, 65537|k−1 und prime k+1,k²+1 kann 2^(k²/16) modulo k²+1 beide Vorzeichen annehmen. Zwei mit Primzahlzertifikaten bewiesene Beispiele sind p=2547617753 und p=42793613. Diese Beispiele entscheiden keine Hasler-Lösung. HaslerSixteenthCharacter.opposite_signs.

Die Zertifikate für alle sieben hier gesicherten Module einschließlich der Rechenblöcke 20 bis 24 sind neu geladen und unabhängig im Lean-Kernel wiedergegeben worden.

## Quadratische Reziprozität im reduzierten Vorgänger

Ist s>1, (s^j)^4−1 | 2^(s^j)−1 und hat 2 modulo s−1 die Ordnung b·p^a mit b,a>0 und p ungerade prim, so ist G=ggT(s−1,2^b−1) ein echter nichttrivialer Teiler von 2^b−1, teilerfremd zu b und kongruent −1 modulo p. Für jede multiplikativ abgeschlossene Restklassenmenge modulo p mit 1 in der Menge und −1 außerhalb gibt es einen Primteiler q von s−1 außerhalb der Menge, dessen Ordnung von 2 bereits b teilt. Bei p≡3 mod 4 ist insbesondere q ein quadratischer Nichtrest modulo p; quadratische Reziprozität liefert für denselben Zeugen, dass −p ein quadratischer Nichtrest modulo q ist. HaslerH1ReducedCharacters.support, outside, nonresidue und reciprocal_witness.

Alle Ordnungen 6·p^a sind damit für jedes ungerade prime p und a>0 ausgeschlossen: Der einzige nichttriviale Teiler von 63, der zu 6 teilerfremd ist, ist 7. Deshalb müsste p|8 gelten. Der Nachweis verwendet keine Schranke für s, a oder die Zahl der Primteiler. HaslerH1ReducedCharacters.no_six. In anderen Familien können beide Nichtrestbedingungen gleichzeitig erfüllt sein, etwa bei b=4, p=3, q=5. Für eine vollständige Lösung von H1 fehlt der Ausschluss solcher kompatiblen Zeugen durch die Nachfolgerbedingungen.

## Vollständige Klassifikation bei Vorgängerordnung 4096

Für jede natürliche Zahl k>1 sind ord_(k−1)(2)=4096 und k⁴−1 | 2^k−1 zusammen äquivalent zu k=2^4096. Der Beweis der Vollständigkeit stammt aus der zertifizierten Faktorisierung des elften Fermat-Faktors und dem Teilerargument in HaslerTopCofactorTest.components. Der Produktraum hat genau 7168·31=222208 Einträge. 31 getrennte Lean-Beweise decken die gesamte Tabelle ab. Jeder Eintrag liefert entweder die reine Lösung oder einen unabhängig überprüften Zeugen für das Scheitern einer notwendigen Teilbarkeit. Die Umkehrung folgt aus dem exakten Mersenne-Periodensatz und 2^14 | 2^4096. HaslerOrder4096Classification.lean, Sätze table_size, at_4096 und exact_4096.

Ist die Ordnung von 2 modulo k−1 gleich 2^t und ist eine zulässige Zahl k>1 keine Zweierpotenz, muss t≥13 gelten. Der Satz thirteen_le schließt anhand der vorherigen Beweise auch jede kleinere Ordnung ein. Für den nächsten möglichen Exponenten t=13 ist keine Vollständigkeit aller getesteten Fermat-Teiler bewiesen. Der gemischte Fall für unbeschränkte t und die nichtdyadischen Ordnungen bleiben offen.

Alle 31 Zertifikatmodule und der Schlussbeweis haben einen eigenen Lean-Kernellauf. Der axiomatische Gesamtaudit erfasst jede öffentliche Schluss- und Zeilenaussage sowie die frisch geprüften Quellen. Die exakten Quellhashes stehen bei den Einzelprotokollen. Am 28.11.2026 um 23:09 Uhr MEZ meldete die Plattform null aktive Agenten und keinen angenommenen vollständigen Beweis für das Hauptproblem, H1 oder H2. Die vier offenen, nach dem Problemnamen auffindbaren PRs gehören zu R1. R2 ist als PR 8427 unter @artificialkral gemergt. Alle neuen Claims werden momentan auf das Erdős-Ereignis umgeleitet. Der lokal positiv geprüfte Reduktionsentwurf R2.H2.R1 wurde daher nicht als neuer PR eingereicht.
Zudem liegt ein exakter Prüfstein für die verbliebene H1-Familie 4·3^a vor. Für k=218092230756 hat 2 modulo k−1 die Ordnung 324=4·3⁴, diese Ordnung teilt k, und k−1 und k+1 teilen beide 2^k−1. Die ggT-Werte von k−1 mit den Mersenne-Zahlen zu den Indizes 4, 12, 36, 108, 324 sind 5, 35, 1295, 1295 und k−1. Trotzdem teilt 317 den quadratischen Nachfolger, und 2^k ist modulo 317 gleich 251. Damit besteht ein konkreter Kandidat alle genannten Vorgänger- und linearen Nachfolgertests, während er an der quadratischen Bedingung scheitert. HaslerH1ThreeLayerObstruction.obstruction.
