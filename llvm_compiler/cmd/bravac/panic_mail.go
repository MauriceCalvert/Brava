package main

import (
	"encoding/binary"
	"fmt"
	"net/netip"
	"strings"

	pkgiface "bravac/pkg"
)

// smtpFloorConfig lays out the socket address and SMTP frames in static
// storage. Keep the four pointer/length pairs in sync with smtp_floor.brava.
func smtpFloorConfig(out *strings.Builder, name string, config *pkgiface.MailConfig, linux bool) error {
	if config == nil || config.Port < 1 || config.Port > 65535 {
		return fmt.Errorf("Mail.config.port must be in 1..65535")
	}
	server := config.Server
	if strings.EqualFold(server, "localhost") {
		server = "127.0.0.1"
	}
	address, err := netip.ParseAddr(server)
	if err != nil || address.Zone() != "" {
		return fmt.Errorf("Mail.config.server must be localhost or an IPv4 or IPv6 address without a zone")
	}
	for _, field := range []struct{ name, mailbox string }{
		{"sender", config.From}, {"recipient", config.To},
	} {
		if !smtpMailbox(field.mailbox) {
			return fmt.Errorf("Mail.config.%s must be a bare ASCII mailbox with a DNS domain", field.name)
		}
	}

	// sockaddr_in and sockaddr_in6 use network byte order for port and
	// address. Only the native IPv6 family differs between the targets.
	var endpoint []byte
	if address.Is4() {
		endpoint = make([]byte, 16)
		endpoint[0] = 2
		ip := address.As4()
		copy(endpoint[4:], ip[:])
	} else {
		endpoint = make([]byte, 28)
		endpoint[0] = 23
		if linux {
			endpoint[0] = 10
		}
		ip := address.As16()
		copy(endpoint[8:], ip[:])
	}
	binary.BigEndian.PutUint16(endpoint[2:], uint16(config.Port))

	frames := []string{
		string(endpoint),
		"MAIL FROM:<" + config.From + ">\r\n",
		"RCPT TO:<" + config.To + ">\r\n",
		"From: <" + config.From + ">\r\nTo: <" + config.To + ">\r\n" +
			"Subject: Brava panic report\r\nMIME-Version: 1.0\r\n" +
			"Content-Type: application/json; charset=UTF-8\r\nContent-Transfer-Encoding: base64\r\n\r\n",
	}
	for index, frame := range frames {
		fmt.Fprintf(out, "%s_%d = private constant [%d x i8] c\"", name, index, len(frame))
		for _, byteValue := range []byte(frame) {
			fmt.Fprintf(out, "\\%02X", byteValue)
		}
		out.WriteString("\"\n")
	}
	out.WriteString(name + " = private constant { ptr, i64, ptr, i64, ptr, i64, ptr, i64 } { ")
	for index, frame := range frames {
		if index != 0 {
			out.WriteString(", ")
		}
		fmt.Fprintf(out, "ptr %s_%d, i64 %d", name, index, len(frame))
	}
	out.WriteString(" }, align 8\n")
	return nil
}

// Support dot-atom mailboxes. Validating the envelope here also prevents
// command and header injection into the static frames.
func smtpMailbox(mailbox string) bool {
	local, domain, ok := strings.Cut(mailbox, "@")
	if !ok || len(mailbox) > 254 || len(local) == 0 || len(local) > 64 || domain == "" {
		return false
	}
	for _, atom := range strings.Split(local, ".") {
		if atom == "" {
			return false
		}
		for _, c := range atom {
			if !smtpAlphaNumeric(c) && !strings.ContainsRune("!#$%&'*+-/=?^_`{|}~", c) {
				return false
			}
		}
	}
	for _, label := range strings.Split(domain, ".") {
		if len(label) == 0 || len(label) > 63 || label[0] == '-' || label[len(label)-1] == '-' {
			return false
		}
		for _, c := range label {
			if !smtpAlphaNumeric(c) && c != '-' {
				return false
			}
		}
	}
	return true
}

func smtpAlphaNumeric(c rune) bool {
	return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9'
}
